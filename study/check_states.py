"""Unregistered checks of study S3c with separate code: library AUROC, own reader, household bootstrap, calibration in the states."""
import json, sys, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
from sklearn.isotonic import IsotonicRegression
from sklearn.metrics import roc_auc_score
import prepare as base
from groups_lib import raw_scores
from study_states import H, MODELS
ROUND = sys.argv[1] == 'single'
CPI = {2022: 292.66 / 251.11, 2023: 304.70 / 251.11}
def read(a):
    y, n = a
    with zipfile.ZipFile(f'data/acs{y}/csv_pus.zip') as z, z.open(n) as f: d = pd.read_csv(f, usecols=lambda c: c in ('ST', 'STATE', 'SERIALNO', 'AGEP', 'SCHL', 'MAR', 'WKHP', 'PINCP', 'PWGTP'), dtype={'SERIALNO': str})
    d = d.rename(columns={'STATE': 'ST'}); tot = d.groupby('ST').PWGTP.sum(); d = d.query('AGEP > 16 and PINCP > 100 and WKHP > 0 and PWGTP >= 1').copy(); d['Y'] = (d.PINCP > 50000 * CPI[y]).astype(int); d['hh'] = f'{y}-' + d.SERIALNO; return y, tot, d
def score(a):
    n, X = a; e = pd.read_pickle('data/adults.pkl'); part = base.split(e.ST.to_numpy()); y = (e.PINCP > 50000).to_numpy().astype(int); tr = np.random.default_rng(base.SEED + 1).permutation(np.flatnonzero(part == 0))[:200000]; c = part == 1; rc, rt = raw_scores(n, e, y, tr, [e[c], X]); rc, rt = (rc.astype(np.float32), rt.astype(np.float32)) if ROUND else (rc, rt); st, w = e.ST.to_numpy()[c], e.PWGTP.to_numpy()[c]; iso = lambda k: IsotonicRegression(out_of_bounds='clip', y_min=.0005, y_max=.9995).fit(rc[k], y[c][k], sample_weight=w[k])
    g = iso(np.ones(c.sum(), bool)).predict(rt); l = np.empty(len(rt)); T = X.ST.to_numpy()
    for s in np.unique(T): l[T == s] = iso(st == s).predict(rt[T == s])
    return {n + '|global': g, n + '|local': l}
def boot(a):
    seed, y, w, s, B = a; rng = np.random.default_rng(seed); o = []
    st, hh, sa, sb = s; n = hh.max() + 1; hs = np.zeros(n, int); hs[hh] = st
    for _ in range(B):                                             # households drawn again inside each state
        m = np.zeros(n)
        for k in np.unique(hs): i = np.flatnonzero(hs == k); m[i] = np.bincount(rng.integers(0, len(i), len(i)), minlength=len(i))
        v = w * m[hh]; f = lambda k: roc_auc_score(y[k], sb[k], sample_weight=v[k]) - roc_auc_score(y[k], sa[k], sample_weight=v[k]); o.append([f(slice(None))] + [f(st == k) for k in np.unique(st)])
    return o
if __name__ == '__main__':
    with Pool(4) as pool:
        L = pool.map(read, [(y, n) for y in CPI for n in ('psam_pusa.csv', 'psam_pusb.csv')], chunksize=1); d = pd.concat([x[2] for x in L], ignore_index=True); sc = {}
        for y in CPI: t = pd.concat([x[1] for x in L if x[0] == y]).groupby(level=0).sum(); print(y, 'residents:', {int(s): int(t[s]) for s in (11, 46, 5, 28, 34)}, 'United States', int(t[t.index <= 56].sum()))
        for r in pool.map(score, [(m, d[['AGEP', 'SCHL', 'MAR', 'WKHP', 'ST']]) for m in MODELS], chunksize=1): sc.update(r)
        y, w, st = d.Y.to_numpy(), d.PWGTP.to_numpy().astype(float), d.ST.to_numpy(); R = json.load(open('results/states_2022_2023.json'))['main']
        for (A, B, U), r in zip(H, R):
            f = lambda k, s: roc_auc_score(y[k], sc[s][k], sample_weight=w[k]); lead = {s: f(st == s, A) - f(st == s, B) for s in np.unique(st)}; k = np.isin(st, U); win = f(k, B) - f(k, A)
            print(f"difference from the test: win {win - r['win']:.1e}, smallest lead {min(lead.values()) - r['min_margin']:.1e}", '(scores rounded to single precision, as in the test)' if ROUND else '(double precision)')
            if ROUND: assert abs(win - r['win']) < 1e-9 and abs(min(lead.values()) - r['min_margin']) < 1e-9
            elif len(sys.argv) > 2: continue
            hh = pd.factorize(d.hh[k])[0]; jobs = [(i, y[k], w[k], (st[k], hh, sc[A][k], sc[B][k]), 100 if len(U) == 2 else 25) for i in range(8)]; b = np.array(sum(pool.map(boot, jobs, chunksize=1), []))
            print(A, 'vs', B, U, f'win {win:.4f} and smallest lead {min(lead.values()):.4f} agree; bootstrap ({len(b)}) 95% of win [{np.quantile(b[:, 0], .025):.4f}, {np.quantile(b[:, 0], .975):.4f}], B ahead on the union in {np.mean(b[:, 0] > 0):.3f}, A ahead in each of these states in {np.mean((b[:, 1:] < 0).all(1)):.3f}')
            for s in U: q = st == s; m = lambda v: np.average(v[q], weights=w[q]); print(f'   state {s}: rate {m(y):.3f}, mean of A {m(sc[A]):.3f}, mean of B {m(sc[B]):.3f}, lead of A {lead[s]:.4f}')
