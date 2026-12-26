"""Study S13 (study/prereg_groupings.md): do two groups still come close to the best blend when the same people are divided into groups that differ more?
groupings_2024.py rehearse 2022   the same analysis on a year used for the rehearsal
groupings_2024.py run             the registered run on the survey of 2024, once
Eight models are fitted and calibrated on 2018 for the whole country. For each way of grouping, every model is made monotone and calibrated inside every group on the people at hand,
so both scores are exactly calibrated in every group of the sample. Then all 56 ordered pairs of models are compared for two income lines.
  loss     best win found over all blends minus the win on the best pair of groups, which is exact
  spread   root mean square distance of the law of the winning score in a group from the mean law, over the norm of the mean centred law"""
import itertools, json, os, sys, time
from multiprocessing import Pool
import numpy as np, pandas as pd
from sklearn.isotonic import IsotonicRegression
import prepare as base
from blend_audit import pairs, search
CPI = {2018: 251.11, 2022: 292.66, 2024: 313.69}; TOL = 2e-4; WIDE = ('age x hours', 'education x age', 'occupation')
def laws(s, y, g, K):
    order = np.argsort(g, kind='stable'); out = []
    for i in np.split(order, np.cumsum(np.bincount(g, minlength=K))[:-1]):
        v, c = np.unique(IsotonicRegression().fit_transform(s[i], y[i]), return_counts=True); out.append((v, c / c.sum()))
    return out
def cdf(L, t): return np.array([np.r_[0, np.cumsum(c)][np.searchsorted(v, t, side='right')] for v, c in L])
def compare(a):
    A, B, LA, LB, p = a; t = np.unique(np.r_[0, 1, np.concatenate([v for v, _ in LA + LB])]); w = np.sqrt(np.diff(t)); FA, FB = ((cdf(L, t[:-1]) - (1 - p)[:, None]) * w for L in (LA, LB))
    U = FA @ FA.T - FB @ FB.T; P = np.outer(p, 1 - p); P = P + P.T; two = pairs(U, P)[0]; m = FB.mean(0)
    return dict(A=A, B=B, best=float(max(search(U, P)[0], two)), pair=float(two), single=float((np.diag(U) / np.diag(P)).max()), spread=float(np.sqrt(((FB - m) ** 2).sum(1).mean() / (m ** 2).sum())))
def groupings(T, known=True):
    age5 = np.digitize(T.AGEP, [30, 40, 50, 60]); age3 = np.digitize(T.AGEP, [35, 52]); hours = np.digitize(T.WKHP, [21, 35, 40, 41, 46, 51])
    return {'random': np.random.default_rng(0).integers(0, 51, len(T)), 'state': T.ST.to_numpy(), 'age x hours': age5 * 10 + hours, 'education x age': T.SCHL.clip(lower=12).to_numpy() * 3 + age3, 'occupation': T.OCCP.to_numpy() // 200}
def study(year):
    import robust_data as rd; from zoo_2018 import fit_scores
    rd.PATH.update({2024: 'data/acs2024/csv_pus.zip'}); T = rd.raw([year]).drop(columns=['home']); d = base.load(None, 'data/adults.pkl'); s18 = d.ST.to_numpy(); part = base.split(s18); out = dict(year=year, people=len(T), parts={})
    for cut in (50000, 200000):
        y = (T.PINCP.to_numpy() > cut * CPI[year] / CPI[2018]).astype(float); o = fit_scores(d, s18, (d.PINCP > cut).to_numpy().astype(int), part, cut, [(T, T.ST.to_numpy())], base.NAMES)[0]
        for name, g in groupings(T).items():
            g = np.unique(g, return_inverse=True)[1]; n, k = np.bincount(g), np.bincount(g, y); keep = ((n >= 500) & (k >= 20) & (n - k >= 20))[g]; h = np.unique(g[keep], return_inverse=True)[1]; K = h.max() + 1; z = y[keep]; p = np.bincount(h, z) / np.bincount(h)
            with Pool(6) as pool:
                L = dict(zip(base.NAMES, pool.starmap(laws, [(o[m + '|global'][keep], z, h, K) for m in base.NAMES], chunksize=1))); R = pool.map(compare, [(a, b, L[a], L[b], p) for a, b in itertools.permutations(base.NAMES, 2)], chunksize=4)
            out['parts'][f'{cut} {name}'] = dict(groups=int(K), comparisons=R); l = np.array([r['best'] - r['pair'] for r in R]); print(f"{cut} {name:<16} {K} groups, spread {np.median([r['spread'] for r in R]):.2f}; a pair loses more than {TOL} in {(l > TOL).sum()} of {len(R)}, at most {l.max():.6f}", flush=True)
    return out
def verdict(out):
    P = out['parts']; loss = lambda k: np.array([r['best'] - r['pair'] for r in P[k]['comparisons']]); above = lambda name: int(sum((loss(f'{c} {name}') > TOL).sum() for c in (50000, 200000))); spread = lambda c, name: np.median([r['spread'] for r in P[f'{c} {name}']['comparisons']])
    wide = sum(above(n) for n in WIDE); V = {'1 random groups: at most 1 of 112': above('random') <= 1, '2 states: at most 8 of 112': above('state') <= 8, '3 the three wide groupings: at least 17 of 336': wide >= 17,
        '4 share in the wide groupings at least twice the share in the states': wide / 336 >= 2 * above('state') / 112 and wide > 0, '5 every wide grouping has a larger spread than the states, on both lines': all(spread(c, n) > spread(c, 'state') for c in (50000, 200000) for n in WIDE), '6 no loss above 0.005': max(loss(k).max() for k in P) <= .005}
    out['counts'] = {n: above(n) for n in ('random', 'state', *WIDE)}; out['verdict'] = {k: bool(v) for k, v in V.items()}; print(out['counts']); [print('HOLDS' if v else 'FAILS', k) for k, v in V.items()]
if __name__ == '__main__':
    t0 = time.time(); run = sys.argv[1] == 'run'; year = 2024 if run else int(sys.argv[2]); name = 'results/groupings_2024.json' if run else f'results/groupings_rehearsal_{year}.json'; assert run or year == 2022; assert not (run and os.path.exists(name)), 'the registered run happens once'
    out = study(year); verdict(out); json.dump(out, open(name, 'w'), indent=1); print(f'{time.time() - t0:.0f}s')
