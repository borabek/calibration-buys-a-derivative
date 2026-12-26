"""A confidence bound for the largest AUROC difference over ALL blends (exploratory).

Delta(w) <= t for every blend  <=>  w'(U - tP)w <= 0 on the simplex. The bootstrap gives the 95% quantile c of
sup_w w'(G - G*)w / w'Pw with G = U - tP at t = max Delta, and the upper bound is max Delta + c.
`python study/band.py coverage` tests it on simulated groups; without arguments it is applied to the states."""
import json, sys, time
from multiprocessing import Pool
import numpy as np
from blend_audit import improve, pairs, search, value

def mats(pos, neg):
    """pos, neg: groups x levels, shares of each group; returns the cross matrix"""
    return pos @ (np.cumsum(neg, 1) - neg / 2).T
def top(G, P):
    """largest w'Gw/w'Pw over blends: exact pairs, then local ascent"""
    b, w = pairs(G, P); K = len(G); i = np.argsort(-np.diag(G) / np.diag(P))[:3]
    return max([improve(G, P, w)[0], improve(G, P, np.full(K, 1 / K))[0]] + [improve(G, P, .9 * np.eye(K)[j] + .1 / K)[0] for j in i])
def bound(cells, n, idx, rng, B=200, alpha=.05):
    """cells: per group an array of counts over joint cells (score A, score B, outcome); idx maps cells to (a, b, y)"""
    a, b, y = idx; La, Lb = a.max() + 1, b.max() + 1; K = len(cells); S = lambda M: (M + M.T) / 2
    def pencil(share):
        out = []
        for lev, L in ((a, La), (b, Lb)):
            p = np.zeros((K, L)); q = np.zeros((K, L))
            for g in range(K): p[g] = np.bincount(lev, share[g] * y, L); q[g] = np.bincount(lev, share[g] * (1 - y), L)
            out.append(mats(p, q))
        prev = share @ y; return S(out[1] - out[0]), S(np.outer(prev, 1 - prev))
    U, P = pencil(cells / n[:, None]); best = search(U, P)[0]; G = U - best * P; dev = []
    for _ in range(B):
        c = np.stack([rng.multinomial(n[g], cells[g] / n[g]) for g in range(K)]) / n[:, None]; Us, Ps = pencil(c); dev.append(top(G - (Us - best * Ps), P))
    return best, float(np.quantile(dev, 1 - alpha))

def candidates(K, rng):
    """all singles, all pairs on a grid of weights, and random blends of three and four groups"""
    i, j = np.triu_indices(K, 1); g = np.linspace(.1, .9, 9); W = np.zeros((len(i) * 9, K)); r = np.arange(len(W)); W[r, np.repeat(i, 9)] = np.tile(g, len(i)); W[r, np.repeat(j, 9)] = 1 - np.tile(g, len(i))
    D = np.zeros((2000, K))
    for d in D: s = rng.choice(K, rng.integers(3, 5), replace=False); d[s] = rng.dirichlet(np.ones(len(s)))
    return np.vstack([np.eye(K), W, D])
def bound_near(cells, n, idx, rng, B=300, alpha=.05):
    """two steps: a 99.5% band for all blends finds the blends that could be the maximiser; the 95.5% quantile of the error over
    those alone is added to the maximum. If w* is the true maximiser, max Delta - max D^ <= Delta(w*) - D^(w*)."""
    a, b, y = idx; La, Lb = a.max() + 1, b.max() + 1; K = len(cells)
    def tables(share): return [np.stack([np.bincount(l, share[g] * z, L) for g in range(K)]) for l, L in ((a, La), (b, Lb)) for z in (y, 1 - y)]
    W = candidates(K, rng)
    def delta(share, W):
        pA, qA, pB, qB = [W @ T for T in tables(share)]; f = lambda p, q: (p * (np.cumsum(q, 1) - q / 2)).sum(1); return (f(pB, qB) - f(pA, qA)) / (pA.sum(1) * qA.sum(1))
    e = delta(cells / n[:, None], W); top = e.max(); E = np.empty((B, len(W)))
    for t in range(B): E[t] = e - delta(np.stack([rng.multinomial(n[g], cells[g] / n[g]) for g in range(K)]) / n[:, None], W)
    E = np.where(np.isfinite(E), E, 1.)          # a resampled group without positives has no AUROC: count the largest error
    c1 = np.quantile(np.abs(E).max(1), .995); near = e >= top - 2 * c1; return top, float(np.quantile(E[:, near].max(1), 1 - alpha + .005))

def simulate(job):
    n0, rep = job; rng = np.random.default_rng(1000 * n0 + rep); K = 8; L = 12; r0 = np.random.default_rng(5)
    A, B, Y = [v.ravel() for v in np.meshgrid(np.arange(L), np.arange(L), [0, 1], indexing='ij')]; x = np.linspace(-2.2, 2.2, L); T = []
    for g in range(K):
        sa, sb, pr = r0.normal(0, .7), r0.normal(0, .7), r0.uniform(.15, .5); da = np.exp(-.5 * (x[A] - .8 * (Y - .5) - sa)**2); db = np.exp(-.5 * (x[B] - .8 * (Y - .5) - sb)**2)
        t = da * db * np.where(Y == 1, 1, 1.); t = np.where(Y == 1, pr * t / t[Y == 1].sum(), (1 - pr) * t / t[Y == 0].sum()); T.append(t)
    T = np.array(T); n = np.full(K, n0); prev = T @ Y
    def X(l): return mats(np.array([np.bincount(l, t * Y, L) for t in T]), np.array([np.bincount(l, t * (1 - Y), L) for t in T]))
    S = lambda M: (M + M.T) / 2; true = search(S(X(B) - X(A)), S(np.outer(prev, 1 - prev)))[0]
    C = np.stack([rng.multinomial(n0, t) for t in T]); b, c = bound(C, n, (A, B, Y), rng, 100); b2, c2 = bound_near(C, n, (A, B, Y), rng); return n0, b, c, true, b2, c2

def states(job):
    a, b, v = job; d = np.load('data/scores_50000.npz'); k = d['part'] == 3; y = d['y'][k].astype(int); g = np.unique(d['state'][k], return_inverse=True)[1]; n = np.bincount(g); K = len(n)
    lev = lambda s: np.searchsorted(np.unique(np.quantile(s, np.linspace(0, 1, 61)[1:-1])), s, side='right'); A, Bb = lev(d[f'{a}|{v}'][k]), lev(d[f'{b}|{v}'][k])
    code, inv = np.unique(np.stack([A, Bb, y]), axis=1, return_inverse=True); C = np.zeros((K, code.shape[1])); np.add.at(C, (g, inv.ravel()), 1)
    best, c = bound(C, n, code, np.random.default_rng(0), 60); return a, b, v, best, c, *bound_near(C, n, code, np.random.default_rng(1), 200)

if __name__ == '__main__':
    t = time.time()
    with Pool(5) as pool:
        if sys.argv[1:] == ['coverage']:
            R = np.array(pool.map(simulate, [(n, r) for n in (100, 400, 1600) for r in range(200)], chunksize=5))
            for n in (100, 400, 1600):
                q = R[R[:, 0] == n]; print(f'n={n} per group: true maximum {q[0, 3]:.4f}, mean estimate {q[:, 1].mean():.4f}, mean width {q[:, 2].mean():.4f}, coverage of the 95% upper bound {(q[:, 1] + q[:, 2] >= q[:, 3]).mean():.3f}; near-maximum version: width {q[:, 5].mean():.4f}, coverage {(q[:, 4] + q[:, 5] >= q[:, 3]).mean():.3f}')
        else:
            from run_audit import NAMES
            R = pool.map(states, [(a, b, 'global') for a in NAMES for b in NAMES if a != b], chunksize=2); point = sum(r[3] <= 0 for r in R); sure = [r for r in R if r[3] + r[4] <= 0]
            print(f'{len(R)} ordered pairs, common outcome, global scores: B behind on every blend in the sample for {point}, and with 95% confidence (each pair) for {len(sure)}; width {min(r[4] for r in R):.4f} to {max(r[4] for r in R):.4f}'); near = [r for r in R if r[5] + r[6] <= 0]; print(f'near-maximum version: {len(near)}; width {min(r[6] for r in R):.4f} to {max(r[6] for r in R):.4f}')
            json.dump([dict(A=r[0], B=r[1], best=r[3], width=r[4], best_near=float(r[5]), width_near=r[6]) for r in R], open('results/states_band.json', 'w'), indent=1)
    print(f'{time.time() - t:.0f}s')
