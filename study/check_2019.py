"""Checks of the 2019 results that were not registered.
1. AUROC values recomputed with an independent library routine.
2. People of one household are not independent: standard errors with households as the unit, and a household bootstrap.
3. Survey weights: the same differences for the state populations instead of the samples (point estimates)."""
import json, os, sys, time, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
from scipy.stats import norm
from sklearn.metrics import roc_auc_score
from sampling_error import influence
from reversal_search import state_influence
from study_2019 import REVERSALS, holm
CACHE = 'data/households_2019.pkl'

def households():
    if os.path.exists(CACHE): return pd.read_pickle(CACHE)
    parts = []
    with zipfile.ZipFile('data/acs2019/csv_pus.zip') as z:
        for name in sorted(n for n in z.namelist() if n.lower().endswith('.csv')):
            with z.open(name) as f: d = pd.read_csv(f, usecols=['SERIALNO', 'ST', 'AGEP', 'PINCP', 'WKHP', 'PWGTP'], dtype={'SERIALNO': str})
            parts.append(d[(d.AGEP > 16) & (d.PINCP > 100) & (d.WKHP > 0) & (d.PWGTP >= 1)][['SERIALNO', 'ST', 'PINCP', 'PWGTP']])
    d = pd.concat(parts, ignore_index=True); d['hh'] = pd.factorize(d.SERIALNO)[0]; d = d.drop(columns='SERIALNO'); d.to_pickle(CACHE); return d

def boot(job):
    A, B, w, seed = job; d = np.load('data/s2_2019_50000.npz'); H = pd.read_pickle(CACHE); rng = np.random.default_rng(seed); st = d['state']; sub = {s: np.flatnonzero(st == s) for s in w}; idx = np.concatenate(list(sub.values())); a, b, y = d[A][idx], d[B][idx], d['y'][idx]
    ug = np.concatenate([np.full(len(i), k) for k, i in enumerate(sub.values())]); ws = np.array(list(w.values())); hh = np.unique(H.hh.to_numpy()[idx], return_inverse=True)[1]; hs = np.zeros(hh.max() + 1, int); hs[hh] = ug; ca, cb = (np.unique(v, return_inverse=True)[1] for v in (a, b)); out = []
    def auc(c, q):
        p = np.bincount(c, q * y); n = np.bincount(c, q * (1 - y)); return (p * (np.cumsum(n) - n / 2)).sum() / (p.sum() * n.sum())
    for _ in range(250):
        m = np.zeros(len(hs))
        for k in range(len(ws)): i = np.flatnonzero(hs == k); m[i] = np.bincount(rng.integers(0, len(i), len(i)), minlength=len(i))
        q = m[hh]; q = q * (ws / np.bincount(ug, q))[ug]; out.append(auc(cb, q) - auc(ca, q))
    return out

if __name__ == '__main__':
    t = time.time(); H = households(); d = np.load('data/s2_2019_50000.npz'); st0 = d['state']; assert (H.ST.to_numpy() == st0).all() and ((H.PINCP > 50000).to_numpy() == d['y']).all()
    o = np.argsort(st0, kind='stable'); y = d['y'][o].astype(int); states, g = np.unique(st0[o], return_inverse=True); K = 51; n = np.bincount(g); hh = H.hh.to_numpy()[o]; W = H.PWGTP.to_numpy()[o].astype(float); reg = json.load(open('results/study_2019.json')); pick = lambda f: d[f][o]
    print(f'{hh.max() + 1} households for {len(y)} people'); hstate = np.zeros(hh.max() + 1, int); hstate[hh] = g; assert (hstate[hh] == g).all()
    def se(h, by=None):                                           # household-clustered standard error, total or per state
        s = np.bincount(hh, h, len(hstate)); nh = np.bincount(hstate); c = nh / (nh - 1); v = np.bincount(hstate, s * s, K) * c; return np.sqrt(v) if by else np.sqrt(v.sum())
    I = {}; get = lambda m: I.setdefault(m, None) or I.__setitem__(m, state_influence(pick(m), y, g)) or I[m]
    rows = []
    for (A, B, w), r in zip(REVERSALS, reg['reversals']):
        v = np.array([w.get(int(s), 0.) for s in states]); u = lambda m: np.unique(pick(m), return_inverse=True)[1]; (a, ha), (b, hb) = influence(u(A), y, g, n, v), influence(u(B), y, g, n, v); k = v[g] > 0; q = (v / n)[g][k]
        lib = roc_auc_score(y[k], pick(B)[k], sample_weight=q) - roc_auc_score(y[k], pick(A)[k], sample_weight=q); assert abs(lib - (b - a)) < 1e-9 and abs(b - a - r['blend']) < 1e-9
        dl = np.array([roc_auc_score(y[g == i], pick(A)[g == i]) - roc_auc_score(y[g == i], pick(B)[g == i]) for i in range(K)]); assert abs(dl.min() - r['min_margin']) < 1e-9
        zs = dl / se(get(A)[1] - get(B)[1], True); zb = (b - a) / se(hb - ha); tot = np.bincount(g, W); qw = (v / tot)[g][k] * W[k]; wb = roc_auc_score(y[k], pick(B)[k], sample_weight=qw) - roc_auc_score(y[k], pick(A)[k], sample_weight=qw)
        wl = np.array([roc_auc_score(y[g == i], pick(A)[g == i], sample_weight=W[g == i]) - roc_auc_score(y[g == i], pick(B)[g == i], sample_weight=W[g == i]) for i in range(K)])
        rows.append(dict(A=A, B=B, blend=b - a, auroc_A=a, auroc_B=b, z_blend=zb, z_states=float(zs.min()), p=float(max(norm.sf(zb), norm.sf(zs.min()))), weighted_blend=float(wb), weighted_states_won=int((wl > 0).sum()), weighted_min_margin=float(wl.min())))
    for r, h in zip(rows, holm([r['p'] for r in rows])): r['holm'] = float(h)
    with Pool(5) as pool: Bt = pool.map(boot, [(A, B, w, s) for A, B, w in REVERSALS for s in range(4)], chunksize=1)
    for i, r in enumerate(rows): b = np.concatenate(Bt[4 * i:4 * i + 4]); r['boot'] = [float(np.quantile(b, .025)), float(np.quantile(b, .975))]; r['boot_share_below_zero'] = float((b <= 0).mean()); print({k: (round(float(v), 4) if isinstance(v, (float, np.floating)) else v) for k, v in r.items()})
    q1 = []
    for r in reg['blends']:                                       # the five blends, households as the unit
        D = {(x['A'], x['B']): x['w'] for x in json.load(open('results/states_50000_discovery.json'))['versions']['global']['pairs']}[r['A'], r['B']]; v = np.where(np.array(D) < 1e-6, 0, D); v /= v.sum(); u = lambda m: np.unique(pick(m + '|global'), return_inverse=True)[1]
        (a, ha), (b, hb) = influence(u(r['A']), y, g, n, v), influence(u(r['B']), y, g, n, v); gA, gB = get(r['A'] + '|global'), get(r['B'] + '|global'); z = [(b - a - (gB[0][i] - gA[0][i])) / se(hb - ha - np.where(g == i, gB[1] - gA[1], 0)) for i in np.flatnonzero(v > 0)]; al = (gB[0] - gA[0]); q1.append(dict(B=r['B'], extra=r['extra'], z=float(min(z)), blend=float(b - a), best_of_51=float(al.max()), best_state=int(states[al.argmax()]))); print(q1[-1])
    json.dump(dict(reversals=rows, blends=q1), open('results/check_2019.json', 'w'), indent=1, default=float); print(f'{time.time() - t:.0f}s')
