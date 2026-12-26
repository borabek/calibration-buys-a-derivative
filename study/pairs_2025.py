"""Study S8, fixed before the survey file of 2025 was published (study/prereg_2025_pairs.md): do two states come close to the best blend of all 51?
pairs_2025.py rehearse 2024   the same analysis on a year that is already known, a dry run
pairs_2025.py verdict 2024    the predictions against stored results, without a new computation
pairs_2025.py run CPI         the registered run, once; CPI is the annual average of 2025 of the series CUUR0000SA0 (Bureau of Labor Statistics)
Eight models are fitted and calibrated on 2018, for the whole country (global) and inside each state (local), for two outcomes. Every ordered pair of models is compared: 4 x 56 = 224.
People count once each, as in the first study of the states. For each comparison
  loss    certified upper bound on the best win over all blends of the 51 states, minus the win on the best pair of states, which is computed exactly
  triples share of the 20,825 triples of states on which some blend of three beats every blend of two of them"""
import itertools, json, os, sys, time
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'checks')
import prepare as base, robust_data as rd, triples as tr
from blend_audit import audit, cross_matrix, pairs, pencil
from zoo_2018 import fit_scores
CPI = {2018: 251.11, 2019: 251.11, 2022: 292.66, 2023: 304.70, 2024: 313.69}; TOL, KEEP, DROP, MOST, SHARE = 2e-4, 10, 56, 1e-3, .015
def one(a):
    A, B, XA, XB, p = a; U, P = pencil(XA, XB, p); two = pairs(U, P)[0]; r = audit(U, P, 2e-5); d = np.diag(U) / np.diag(P); Q = tr.pair_best(U, P); i, j, k = tr.T.T; t = np.maximum(np.maximum(Q[i, j], Q[i, k]), Q[j, k])
    return dict(A=A, B=B, single=float(d.max()), pair=float(two), best=float(max(r['best'], two)), upper=float(max(r['upper'], two)), groups=int((r['w'] > 1e-4).sum()) if r['best'] > two + 1e-6 else 2, triples=float((tr.margin(U, P, t + 1e-9) < 0).mean()))
def study(year, cpi):
    import pandas as pd
    rd.PATH.update({2024: 'data/acs2024/csv_pus.zip', 2025: 'data/acs2025/csv_pus.zip'}); T = rd.raw([year]); T = T.drop(columns=['home']); st = T.ST.to_numpy(); states, g = np.unique(st, return_inverse=True); K = len(states); assert K == 51
    d = base.load(None, 'data/adults.pkl'); s18 = d.ST.to_numpy(); part = base.split(s18); out = dict(year=year, cpi=cpi, people=len(T), parts={})
    for cut in (50000, 200000):
        y = (T.PINCP.to_numpy() > cut * cpi / CPI[2018]).astype(int); n = np.bincount(g); p = np.bincount(g, y) / n
        o = fit_scores(d, s18, (d.PINCP > cut).to_numpy().astype(int), part, cut, [(T, st)], base.NAMES)[0]
        for v in ('global', 'local'):
            X = {m: cross_matrix(np.unique(o[f'{m}|{v}'], return_inverse=True)[1], y, g, K) for m in base.NAMES}
            with Pool(4) as pool: R = pool.map(one, [(a, b, X[a], X[b], p) for a, b in itertools.permutations(base.NAMES, 2)], chunksize=1)
            out['parts'][f'{cut} {v}'] = R; show(f'{cut} {v}', R)
    return out
def loss(r): return r['upper'] - r['pair']
def show(tag, R):
    l = np.array([loss(r) for r in R]); print(f"{tag:<14} loss above {TOL}: {(l > TOL).sum()} of {len(R)}, largest {l.max():.6f}; most groups used {max(r['groups'] for r in R)}; three beat two in {np.mean([r['triples'] for r in R]):.2%} of the triples; two beat one in {sum(r['pair'] > r['single'] + 1e-9 for r in R)} comparisons", flush=True)
def verdict(out):
    L = [loss(r) for R in out['parts'].values() for r in R]; n = sum(x > TOL for x in L); s = {k: float(np.mean([r['triples'] for r in R])) for k, R in out['parts'].items()}; out['verdict'] = dict(above=int(n), first=bool(n <= KEEP), dropped=bool(n > DROP), largest=float(max(L)), second=bool(max(L) <= MOST), triples=s, third=bool(max(s.values()) <= SHARE))
    print(f"prediction 1, a loss above {TOL} in at most {KEEP} of 224 comparisons: {n}, {'HOLDS' if n <= KEEP else 'FAILS'}" + ('; the claim is dropped' if n > DROP else '')); print(f"prediction 2, no loss above {MOST}: {max(L):.6f}, {'HOLDS' if max(L) <= MOST else 'FAILS'}"); print(f"prediction 3, three beat two in at most {SHARE:.1%} of the triples in each of the four parts: {'HOLDS' if max(s.values()) <= SHARE else 'FAILS'}", flush=True)
if __name__ == '__main__':
    if sys.argv[1] == 'verdict': name = f"results/pairs_{'' if sys.argv[2] == '2025' else 'rehearsal_'}{sys.argv[2]}.json"; out = json.load(open(name)); verdict(out); json.dump(out, open(name, 'w'), indent=1); sys.exit()
    t0 = time.time(); mode = sys.argv[1]; name = 'results/pairs_2025.json' if mode == 'run' else f'results/pairs_rehearsal_{sys.argv[2]}.json'; assert mode in ('run', 'rehearse') and (mode != 'run' or not os.path.exists(name)), 'the registered run happens once'
    year, cpi = (2025, float(sys.argv[2])) if mode == 'run' else (int(sys.argv[2]), CPI[int(sys.argv[2])]); assert mode == 'run' or year < 2025
    out = study(year, cpi); verdict(out); json.dump(out, open(name, 'w'), indent=1); print(f'{time.time() - t0:.0f}s')
