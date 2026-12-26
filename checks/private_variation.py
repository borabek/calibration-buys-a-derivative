"""Why two states are enough, without a random model. q(v) = v'(U - tP)v, t the win on the best pair v0. Split the form around v0 into a convex part |x|^2 and a concave part -|y|^2. Then for every blend v
    q(v) <= max over groups h of q(h) + |y_h - y_v0|^2,
because q + |y - y_v0|^2 is convex. So if every group falls short by more than its own variation |y_h - y_v0|^2, no blend beats the pair. There are many splits, one for each choice of positive scales of the groups;
the scales are tuned by a short iteration, and every step gives a valid bound. No optimiser over blends is used.
private_variation.py states   the 224 comparisons of 2018 from the stored matrices, and 500 random problems against a search
private_variation.py YEAR     the same for 2022, 2023 or 2024 (reads the survey file)"""
import itertools, json, sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'study'); sys.path.insert(0, 'checks')
from blend_audit import pairs, pencil, search
TOP = (np.random.default_rng(0).normal(size=(200000, 51)) ** 2).max(1).mean()                 # mean of the largest of 51 squared standard normals
def split(M, v, D):
    """squared lengths |y_h - y_v|^2 for the split with scales D"""
    C = np.eye(len(M)) - v; K = C @ M @ C.T; e, V = np.linalg.eigh(D[:, None] * K * D); Y = V * np.sqrt(np.maximum(-e, 0)) / D[:, None]; return (Y ** 2).sum(1)
def bound(U, P, steps=60):
    """win on the best pair, bound on the extra win of any blend, groups that violate the criterion in the unscaled split"""
    t, v = pairs(U, P); M = U - t * P; d = np.diag(M); D = np.ones(len(M)); best = np.inf; first = None; floor = np.diag(P).min()
    for _ in range(steps):
        f = d + split(M, v, D); best = min(best, max(f.max(), 0) / floor); first = first if first is not None else int((f > 1e-12).sum())
        if best < 1e-10: break
        D *= np.exp(.3 * f / abs(f).max())
    return t, best, first
def threshold(U, P, t):
    """trace of the private variation of B over (largest direction of A) x (mean of the largest of n squared normals - 1)"""
    n = len(U); C = np.eye(n) - 1 / n; e = np.linalg.eigvalsh(C @ (U - t * P) @ C) / n; return -e[e < 0].sum() / (e[-1] * (TOP - 1))
def one(a): U, P, known = a; t, b, f = bound(U, P); return t, b, f, (search(U, P)[0] if known is None else known)
def report(tag, R):
    t, b, f, top = np.array(R).T; assert (top - t <= b + 1e-9).all(), 'a blend beats the bound'
    print(f'{tag:<14} extra win of any blend at most 0.0002 by the criterion in {(b <= 2e-4).sum()} of {len(b)}, exactly 0 in {(b < 1e-10).sum()}; largest bound {b.max():.4f}; largest extra win found {max(top - t):.6f}', flush=True); return int((b <= 2e-4).sum())
if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'states'
    if mode == 'states':
        rng = np.random.default_rng(1); T = []
        for _ in range(500):
            n, m = int(rng.integers(3, 15)), int(rng.integers(1, 5)); a, b = rng.normal(size=(2, n, m)) * rng.exponential(size=(2, 1, m)); a, b = a + rng.normal(size=m), b + rng.normal(size=m); p = rng.uniform(.1, .9, n); T.append((a @ a.T - b @ b.T, (np.outer(p, 1 - p) + np.outer(1 - p, p)) / 2, None))
        with Pool(4) as pool: report('500 random', pool.map(one, T))
        tot, th = 0, []
        for cut in (50000, 200000):
            D = json.load(open(f'results/states_{cut}_confirmation.json')); p = np.array(D['prevalence'])
            for v, W in D['versions'].items():
                L = [pencil(np.array(W['X'][x['A']]), np.array(W['X'][x['B']]), p) for x in W['pairs']]
                with Pool(4) as pool: R = pool.map(one, [(U, P, None) for U, P in L])
                tot += report(f'{cut} {v}', R); th.append([threshold(U, P, r[0]) for (U, P), r in zip(L, R)])
        print(f'all four parts: {tot} of 224'); print('private variation of B over the threshold of the random model, medians', ' '.join(f'{np.median(x):.2f}' for x in th), f'below 1 in {sum((np.array(x) < 1).sum() for x in th)} of 224, mean largest square {TOP:.2f}')
    else:
        import pairs_2025 as s; year = int(mode); from blend_audit import cross_matrix; import prepare as base, robust_data as rd; from zoo_2018 import fit_scores
        rd.PATH.update({2024: 'data/acs2024/csv_pus.zip'}); T = rd.raw([year]).drop(columns=['home']); st = T.ST.to_numpy(); g = np.unique(st, return_inverse=True)[1]; d = base.load(None, 'data/adults.pkl'); s18 = d.ST.to_numpy(); part = base.split(s18); known = json.load(open(f'results/pairs_rehearsal_{year}.json')); tot = 0
        for cut in (50000, 200000):
            y = (T.PINCP.to_numpy() > cut * s.CPI[year] / s.CPI[2018]).astype(int); p = np.bincount(g, y) / np.bincount(g); o = fit_scores(d, s18, (d.PINCP > cut).to_numpy().astype(int), part, cut, [(T, st)], base.NAMES)[0]
            for v in ('global', 'local'):
                X = {m: cross_matrix(np.unique(o[f'{m}|{v}'], return_inverse=True)[1], y, g, 51) for m in base.NAMES}; J = [(*pencil(X[a], X[b], p), r['best']) for (a, b), r in zip(itertools.permutations(base.NAMES, 2), known['parts'][f'{cut} {v}'])]
                with Pool(4) as pool: R = pool.map(one, J)
                assert max(abs(r[0] - q['pair']) for r, q in zip(R, known['parts'][f'{cut} {v}'])) < 1e-9; tot += report(f'{year} {cut} {v}', R)
        print(f'{year}, all four parts: {tot} of 224')
