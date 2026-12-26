"""Study S3c: do rankings reverse for the population of a few states? Models and calibration from 2018, test on 2022 and 2023 pooled.
`test 2019` repeats a known case as a dry run. `test 2022 2023` is the registered test and runs once.
The standard error is the larger of two: households as the unit, and replicate weights, one survey year perturbed at a time."""
import json, os, sys, time, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
from scipy import sparse
from scipy.stats import norm
import prepare as base
from groups_lib import *
from study_2019 import holm
H = [('logit:3+mar|global', 'logit:edu-hours|local', (11, 46)), ('logit:3+mar|global', 'boost:age-edu|local', (11, 46)), ('boost:edu-hours|global', 'logit:edu-hours|local', (5, 28, 34))]
MODELS = sorted({m.split('|')[0] for h in H for m in h[:2]}); REP = [f'PWGTP{i}' for i in range(1, 81)]; COLS = ['AGEP', 'SCHL', 'MAR', 'WKHP', 'PINCP', 'PWGTP']
PATH = {2019: 'data/acs2019/csv_pus.zip', 2022: 'data/acs2022/csv_pus.zip', 2023: 'data/acs2023/csv_pus.zip'}
CUT = {2019: 50000, 2022: 50000 * 292.66 / 251.11, 2023: 50000 * 304.70 / 251.11}          # 50,000 dollars of 2018, consumer price index; 2019 as registered before
def part_file(a):
    path, name = a; out = []
    with zipfile.ZipFile(path) as z:
        with z.open(name) as f: st = 'ST' if 'ST' in pd.read_csv(f, nrows=0).columns else 'STATE'
        with z.open(name) as f:
            for d in pd.read_csv(f, usecols=COLS + REP + [st, 'SERIALNO'], chunksize=300000, dtype={'SERIALNO': str, **{c: np.int16 for c in REP}}):
                d = d[(d.AGEP > 16) & (d.PINCP > 100) & (d.WKHP > 0) & (d.PWGTP >= 1)].rename(columns={st: 'ST'}); assert d[COLS].notna().all().all(); out.append(d)
    return pd.concat(out, ignore_index=True)
def load(years):
    names = [(PATH[y], n) for y in years for n in sorted(n for n in zipfile.ZipFile(PATH[y]).namelist() if n.lower().endswith('.csv'))]
    with Pool(4) as pool: L = pool.map(part_file, names, chunksize=1)
    for d, (p, _) in zip(L, names): d['year'] = {v: k for k, v in PATH.items()}[p]
    d = pd.concat(L, ignore_index=True); d['hh'] = pd.factorize(d.year.astype(str) + d.SERIALNO)[0]; return d
def dev():
    d = base.load(None, 'data/adults.pkl'); part = base.split(d.ST.to_numpy()); y = (d.PINCP > 50000).to_numpy().astype(int); return d, part, y
def fit(a):
    name, X = a; d, part, y = dev(); tr = np.random.default_rng(base.SEED + 1).permutation(np.flatnonzero(part == 0))[:200000]; r = raw_scores(name, d, y, tr, [d.iloc[part == 1], X]); assert np.allclose(r[0], np.load('data/pop_raw_2019.npz')[name + '|c'], atol=1e-6); return name, [x.astype(np.float32) for x in r]
def auc(pos, neg): return (pos * (np.cumsum(neg, -1) - neg / 2)).sum(-1) / (pos.sum(-1) * neg.sum(-1))
def analyse(d, cut, raw, h):
    A, B, st = h; e18, part, y18 = dev(); c = part == 1; names, g = np.unique(d.ST.to_numpy(), return_inverse=True); n18, g18 = np.unique(e18.ST.to_numpy(), return_inverse=True); assert (names == n18).all() and len(names) == 51
    yr = d.year.to_numpy(); years = np.unique(yr); y = (d.PINCP.to_numpy() > np.array([cut[k] for k in yr])).astype(int); W = d.PWGTP.to_numpy().astype(float) / len(years); K = 51; use = np.isin(names, st); w18 = e18.PWGTP.to_numpy().astype(float)[c]
    R = d[REP].to_numpy(); S = Sample(y, g, W, d.hh.to_numpy()); sc, T = [], []
    for m in (A, B):
        n, v = m.split('|'); s = calibrate(raw[n][0], y18[c], w18, g18[c], raw[n][1], g, v == 'local'); cat = np.unique(s, return_inverse=True)[1]; L = cat.max() + 1; t = []
        for k in years: q = yr == k; M = sparse.csr_matrix((np.ones(q.sum()), (g[q] * L + cat[q] + K * L * (1 - y[q]), np.arange(q.sum()))), shape=(2 * K * L, q.sum())); t.append((M @ np.c_[W[q], R[q].astype(float) / len(years)]).reshape(2, K, L, 81))
        sc.append(s); T.append(t)
    def theta(j, r):                                              # margins of A in each state and win of B on the union, with replicate r in year j
        o = []
        for t in T: x = sum(u[..., r if i == j else 0] for i, u in enumerate(t)); o.append((auc(x[0], x[1]), auc(x[0][use].sum(0), x[1][use].sum(0))))
        return np.r_[o[0][0] - o[1][0], o[1][1] - o[0][1]], o[0][1], o[1][1]
    e, ua, ub = theta(0, 0); rep = np.sqrt(4 / 80 * sum((theta(j, r)[0] - e)**2 for j in range(len(years)) for r in range(1, 81)))
    (a1, h1), (a2, h2) = S.singles(sc[0]), S.singles(sc[1]); v = np.where(use, S.share, 0); v /= v.sum(); (x, hx), (z, hz) = S.influence(sc[0], v), S.influence(sc[1], v); assert np.allclose(np.r_[a1 - a2, z - x], e, atol=1e-9)
    hh = np.r_[S.se_groups(h1 - h2), S.se(hz - hx)]; zz = e / np.maximum(rep, hh); return dict(A=A, B=B, states=list(st), share=[round(float(q), 3) for q in v[use]], people=int(use[g].sum()), rate=float(v @ S.p), groups_won=int((e[:-1] > 0).sum()), min_margin=float(e[:-1].min()), weakest_state=int(names[zz[:-1].argmin()]), z_groups=float(zz[:-1].min()), auroc_A=float(ua), auroc_B=float(ub), win=float(e[-1]), se_households=float(hh[-1]), se_replicates=float(rep[-1]), z_blend=float(zz[-1]), p=float(norm.sf(zz.min())))
def show(tag, R):
    for r, x in zip(R, holm([r['p'] for r in R])): r['holm'] = float(x); print(f"{tag} {r['A']} vs {r['B']} on {r['states']} {r['share']} ({r['people']} people, rate {r['rate']:.3f}): A ahead in {r['groups_won']}/51, from {r['min_margin']:.4f} (z {r['z_groups']:.1f}, state {r['weakest_state']}); union {r['auroc_A']:.4f} against {r['auroc_B']:.4f}, B wins by {r['win']:+.4f} (z {r['z_blend']:.1f}; errors {r['se_households']:.4f}, {r['se_replicates']:.4f}); p {r['p']:.2g}, corrected {r['holm']:.2g}", flush=True)
    return R
if __name__ == '__main__':
    years = [int(x) for x in sys.argv[2:]]; name = 'results/states_' + '_'.join(map(str, years)) + '.json'; assert years == [2019] or not os.path.exists(name), 'the test is run once'; t0 = time.time(); d = load(years)
    with Pool(4) as pool: raw = dict(pool.map(fit, [(m, d[['AGEP', 'SCHL', 'MAR', 'WKHP']]) for m in MODELS], chunksize=1))
    out = {'main': show('MAIN', [analyse(d, CUT, raw, h) for h in H])}; m = out['main']
    if len(years) > 1:
        print('prediction 1, at least one of the two old reversals:', 'HOLDS' if any(r['holm'] < .05 for r in m[:2]) else 'FAILS'); print('prediction 2, the new three-state reversal:', 'HOLDS' if m[2]['holm'] < .05 else 'FAILS')
        for y in years: q = (d.year == y).to_numpy(); out[str(y)] = show(f'secondary, {y} alone:', [analyse(d[q].reset_index(drop=True), CUT, {k: (a, b[q]) for k, (a, b) in raw.items()}, h) for h in H])
        out['nominal'] = show('secondary, 50,000 current dollars:', [analyse(d, dict.fromkeys(years, 50000), raw, h) for h in H])
    json.dump(out, open(name, 'w'), indent=1); print(f'{time.time() - t0:.0f}s')
