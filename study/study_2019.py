"""Studies S2 and S3: models, calibration, blends and hypotheses fixed on 2018, tested once on the 2019 survey.

  score 2018 | score 2019   fit on the 2018 training part, calibrate on the 2018 calibration part, score the target people
  test  2018 | test  2019   run every registered test. 2018 is a dry run of the code on data already used."""
import json, os, sys, time, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
from scipy.stats import norm
import prepare as base
from blend_audit import cross_matrix
from run_audit import NAMES, certificate, one
from sampling_error import influence
from reversal_search import blend_z, state_influence, tables
from band_pointwise import Problem

RELSHIPP = {20: 0, 21: 1, 23: 1, 22: 13, 24: 13, 25: 2, 26: 3, 27: 4, 28: 5, 29: 6, 30: 7, 31: 8, 32: 9, 33: 10, 34: 12, 35: 14, 36: 15, 37: 16, 38: 17}
REVERSALS = [('logistic-3|global', 'logistic-2|local', {11: .5, 46: .5}), ('logistic-3|global', 'logistic-2-state|global', {11: .5, 46: .5}), ('logistic-3|global', 'logistic-2-state|local', {11: .5, 46: .5}),
             ('boosting-3|global', 'logistic-3|local', {11: .4, 28: .6}), ('extra-trees|global', 'boosting-no-job|local', {11: .5, 46: .5})]
EXTRA = ['logistic-2', 'logistic-2-state', 'boosting-3', 'boosting-no-job']

def load_2019(path='data/acs2019/csv_pus.zip', cache='data/adults_2019.pkl'):
    if os.path.exists(cache): return pd.read_pickle(cache)
    parts = []; cols = [c for c in base.FEATURES if c != 'RELP'] + ['RELSHIPP', 'ST', 'PINCP', 'PWGTP']
    with zipfile.ZipFile(path) as z:
        for name in sorted(n for n in z.namelist() if n.lower().endswith('.csv')):
            with z.open(name) as f: d = pd.read_csv(f, usecols=cols)
            d = d[(d.AGEP > 16) & (d.PINCP > 100) & (d.WKHP > 0) & (d.PWGTP >= 1)].copy(); d['RELP'] = d.pop('RELSHIPP').map(RELSHIPP); assert d.RELP.notna().all(); parts.append(d.fillna(-1).astype(np.int32))
    d = pd.concat(parts, ignore_index=True); d.to_pickle(cache); return d

def score(year):
    from zoo_2018 import fit_scores
    d = base.load(None, 'data/adults.pkl'); state = d.ST.to_numpy(); part = base.split(state); T = load_2019() if year == 2019 else d.iloc[np.flatnonzero(part >= 2)]; st = T.ST.to_numpy(); assert len(np.unique(st)) == 51
    for outcome, names in ((50000, NAMES + EXTRA), (200000, NAMES)):
        o = fit_scores(d, state, (d.PINCP > outcome).to_numpy().astype(int), part, outcome, [(T, st)], names)[0]
        np.savez_compressed(f'data/s2_{year}_{outcome}.npz', state=st, y=(T.PINCP > outcome).to_numpy().astype(int), **o); print(year, outcome, len(T), 'people scored', flush=True)

def holm(p):
    o = np.argsort(p); m = len(p); h = 0; out = np.empty(m)
    for i, j in enumerate(o): h = max(h, min(1, (m - i) * p[j])); out[j] = h
    return out

def band(job):
    path, a, b = job; S, y, g, st = tables(path); lev = lambda s: np.searchsorted(np.unique(np.quantile(s, np.linspace(0, 1, 61)[1:-1])), s, side='right')
    code, inv = np.unique(np.stack([lev(S[a + '|global']), lev(S[b + '|global']), y]), axis=1, return_inverse=True); C = np.zeros((len(st), code.shape[1])); np.add.at(C, (g, inv.ravel()), 1); r = Problem(C, code).bound(); return a, b, float(r[0]), float(r[1])

def test(year):
    out = dict(year=year); name = f'results/study_{year}.json'; assert year == 2018 or not os.path.exists(name), 'the 2019 test is run once'; t = time.time(); say = lambda q, ok, s: (out.setdefault(q, dict(holds=bool(ok), text=s)), print(q, 'HOLDS' if ok else 'FAILS', '|', s, flush=True))
    path = f'data/s2_{year}_50000.npz'; S, y, g, st = tables(path); K = len(st); n = np.bincount(g); start = np.r_[0, np.cumsum(n)][:-1]; vec = lambda w: np.array([w.get(int(s), 0.) for s in st]); out['n'] = n.tolist(); out['states'] = st.tolist()
    print(f'{len(y)} people, {K} groups, smallest {n.min()}, prevalence {y.mean():.3f}')
    I = {m: state_influence(S[m], y, g) for m in sorted({f'{m}|global' for m in NAMES} | {x for r in REVERSALS for x in r[:2]})}
    # Q1: the five blends that passed in 2018
    rows = [r for r in json.load(open('results/states_sampling_error.json')) if r['holm_own'] < .05]; assert len(rows) == 5 and all(r['version'] == 'global' and r['outcome'] == 50000 for r in rows)
    D = {(o['A'], o['B']): o for o in json.load(open('results/states_50000_discovery.json'))['versions']['global']['pairs']}; states18 = json.load(open('results/states_50000_discovery.json'))['states']; q1 = []
    for r in rows:
        w0 = np.where(np.array(D[r['A'], r['B']]['w']) < 1e-6, 0, D[r['A'], r['B']]['w']); w = vec(dict(zip(states18, w0 / w0.sum()))); u = lambda x: np.unique(S[x + '|global'], return_inverse=True)[1]; (b, hb), (a, ha) = (influence(u(r[k]), y, g, n, w) for k in 'BA'); h = hb - ha; z = []; ex = []
        for i in np.flatnonzero(w > 0):
            hs = np.where(g == i, I[r['B'] + '|global'][1] - I[r['A'] + '|global'][1], 0); e = b - a - (I[r['B'] + '|global'][0][i] - I[r['A'] + '|global'][0][i]); ex.append(e); z.append(e / np.sqrt(((h - hs)**2).sum()))
        q1.append(dict(A=r['A'], B=r['B'], w={int(st[i]): round(float(w[i]), 3) for i in np.flatnonzero(w > 0)}, blend=float(b - a), extra=float(min(ex)), extra_2018=r['extra_own'], z=float(min(z)), p=float(norm.sf(min(z)))))
    for r, h in zip(q1, holm([r['p'] for r in q1])): r['holm'] = float(h); print('   ', r)
    out['blends'] = q1; s = sum(r['holm'] < .05 for r in q1); say('Q1', s >= 4, f'{s} of 5 blends beat each of their own states again (needs 4)')
    # Q2: ranking reversals
    q2 = []
    for A, B, w in REVERSALS:
        d = I[A][0] - I[B][0]; z = d / np.sqrt(np.add.reduceat((I[A][1] - I[B][1])**2, start)); e, se = blend_z(S[A], S[B], y, g, vec(w)); q2.append(dict(A=A, B=B, w=w, states_won=int((d > 0).sum()), min_margin=float(d.min()), median_margin=float(np.median(d)), z_states=float(z.min()), blend=e, se=se, z_blend=e / se, p=float(max(norm.sf(z.min()), norm.sf(e / se))))) 
    for r, h in zip(q2, holm([r['p'] for r in q2])): r['holm'] = float(h); print('   ', r)
    out['reversals'] = q2; s = sum(r['holm'] < .05 for r in q2); say('Q2', s >= 3, f'{s} of 5 reversals significant (needs 3)')
    # Q3 to Q5: audits of all pairs
    tot = {}; h2 = 0; cert = {}
    with Pool(5) as pool:
        for outcome in (50000, 200000):
            T, yy, gg, _ = tables(f'data/s2_{year}_{outcome}.npz'); p = np.bincount(gg, yy) / n; sc = float((1 / (2 * p * (1 - p))).max()); out[f'prevalence_{outcome}'] = p.tolist()
            for v in ('global', 'local'):
                X = {m: cross_matrix(np.unique(T[f'{m}|{v}'], return_inverse=True)[1], yy, gg, K) for m in NAMES}; R = pool.map(one, [(a, b, X[a], X[b], p) for a in NAMES for b in NAMES if a != b], chunksize=1); h = np.array([r['best'] - r['best1'] for r in R]); tot[outcome, v] = h.sum(); out[f'pairs_{outcome}_{v}'] = R
                hid = max(r['upper'] - r['best2'] for r in R); h2 = max(h2, hid) if outcome == 50000 else h2; print(f'    {outcome} {v}: hidden(1) sum {h.sum():.3f}, above 1e-3 in {(h > 1e-3).sum()}, largest {h.max():.4f}; hidden(2) certified {hid:.1e}; A at least as good everywhere {sum(r["best1"] <= 0 for r in R)}, reversed {sum(r["best1"] <= 0 and r["best"] > 1e-6 for r in R)}', flush=True)
                if outcome == 50000: cert[v] = {m: certificate(T[f'{m}|{v}'], gg, K, sc)[3] for m in NAMES}
        say('Q3', h2 < 1e-3, f'largest win hidden from pairs, common outcome, both versions: {h2:.1e} (needs < 1e-3)')
        share = np.mean([cert['global'][m] < 1e-3 for m in NAMES]); more = sum(cert['local'][m] > cert['global'][m] for m in NAMES); out['certificate'] = cert; say('Q4', share >= .8 and more == 8, f'certificate(4) below 1e-3 for {share:.0%} of pairs with global scores (needs 80%); larger with local scores for {more} of 8 models (needs 8)')
        rat = tot[50000, 'local'] / tot[50000, 'global']; say('Q5', rat <= .5 and tot[200000, 'local'] > tot[200000, 'global'], f'common outcome: local/global sum of hidden(1) {rat:.2f} (needs <= 0.5); rare outcome: local {tot[200000, "local"]:.3f} against global {tot[200000, "global"]:.3f} (needs larger)')
        P = [r for r in json.load(open('results/states_band_pointwise.json')) if r['best'] <= 0]; assert len(P) == 18; R = pool.map(band, [(path, r['A'], r['B']) for r in P], chunksize=1); out['band'] = [dict(A=r[0], B=r[1], best=r[2], upper=r[3]) for r in R]
        s = sum(r[3] <= 0 for r in R); [print('    open:', r) for r in R if r[3] > 0]; say('Q6', s >= 16, f'{s} of 18 comparisons settled for every blend at 95% each (needs 16)')
    json.dump(out, open(name, 'w'), indent=1); print(f'{time.time() - t:.0f}s, wrote {name}')

if __name__ == '__main__': {'score': score, 'test': test}[sys.argv[1]](int(sys.argv[2]))
