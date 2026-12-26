"""The constant for score laws with several inner values.
Part 1: smooth families in which every group has two inner values x_1(t), x_2(t) that sweep disjoint ranges. Predicted: k^2 |F_v - F_w|^2 -> I^3 / 12 with I = int (w^2 sum q_j^2 |x_j'|)^(1/3), at most 1/12.
Part 2: V_k, the value of the game in which one side picks a law for u in [0,1] and the other picks k - 1 levels; the payoff is the squared distance from u to the levels, 0 and 1. Grid values, by linear programming.
Part 3: random search for the largest k^2 min_v |F_v - F_w|^2 with 1, 2 or 3 inner values per group, exact over all supports of size k, signs of v not imposed (so the true loss is at least this)."""
import itertools, time
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
def smooth(name, w, q, x, dx, k, n=400000):
    t = (np.arange(n) + .5) / n; H = sum(a(t) ** 2 * abs(d(t)) for a, d in zip(q, dx)); W = w(t); W = W / W.mean(); f = (W * W * H) ** (1 / 3); I = f.mean(); phi = f / I; Phi = (np.cumsum(phi) - phi / 2) / n
    y = np.interp((np.arange(k) + .5) / k, Phi, t); v = np.interp(y, t, W / phi); v /= v.sum(); s = np.linspace(0, 1, 200001); F = np.zeros_like(s)
    for a, X in zip(q, x): o = np.argsort(X(y)); c = np.r_[0, np.cumsum((v * a(y))[o])]; F += c[np.searchsorted(X(y)[o], s, side='right')]; o = np.argsort(X(t)); F -= np.interp(s, X(t)[o], np.cumsum((W * a(t))[o]) / n)
    return k * k * (F ** 2).mean() * 12, I ** 3
def game(k, g):
    u = np.linspace(0, 1, g + 1); C = list(itertools.combinations(range(1, g), k - 1)); L = np.array(C, dtype=int).reshape(len(C), k - 1); lev = np.c_[np.zeros(len(L)), u[L], np.ones(len(L))]; D = np.abs(lev[:, None] - u[None, :, None]).min(2) ** 2
    return -linprog(np.r_[np.zeros(g + 1), -1], A_ub=np.c_[-D, np.ones(len(D))], b_ub=np.zeros(len(D)), A_eq=np.r_[np.ones(g + 1), 0][None], b_eq=[1], bounds=[(0, None)] * (g + 1) + [(None, None)], method='highs').fun
def loss(X, Q, z, w, S, k):
    pts = np.unique(np.r_[0, X.ravel(), 1]); mid = (pts[1:] + pts[:-1]) / 2; F = ((1 - Q.sum(1)) * z)[:, None] + ((X[:, :, None] < mid) * Q[:, :, None]).sum(1); F = (F - w @ F) * np.sqrt(np.diff(pts)); G = F @ F.T
    y = np.linalg.solve(G[S[:, :, None], S[:, None, :]] + 1e-11 * np.eye(k), np.ones((len(S), k, 1)))[:, :, 0].sum(1); return 1 / y.max()
def climb(a):
    L, N, k, seed, T = a; rng = np.random.default_rng(seed); S = np.array(list(itertools.combinations(range(N), k))); best = 0; end = time.time() + T
    while time.time() < end:
        X, Q, z, w = rng.random((N, L)), rng.dirichlet(np.r_[np.ones(L) * 2, .3], N)[:, :L], rng.random(N), rng.dirichlet(np.ones(N) * 5); s = loss(X, Q, z, w, S, k); sig, stall = .3, 0
        while time.time() < end and stall < 500:
            X2, Q2, z2, w2 = X.copy(), Q.copy(), z.copy(), w.copy(); i, c = rng.integers(N), rng.integers(4)
            if c == 0: j = rng.integers(L); X2[i, j] = np.clip(X2[i, j] + sig * rng.normal(), 0, 1)
            elif c == 1: q = np.r_[Q2[i], 1 - Q2[i].sum()].clip(0) * np.exp(3 * sig * rng.normal(size=L + 1)) + sig * rng.random(L + 1) ** 4; Q2[i] = (q / q.sum())[:L]
            elif c == 2: w2 *= np.exp(sig * rng.normal(size=N) * (rng.random(N) < .4)); w2 /= w2.sum()
            else: z2[i] = np.clip(z2[i] + sig * rng.normal(), 0, 1)
            t = loss(X2, Q2, z2, w2, S, k)
            if t > s: X, Q, z, w, s, stall = X2, Q2, z2, w2, t, 0; sig = min(.5, 1.15 * sig)
            else: stall += 1; sig = max(.003, .985 * sig)
        best = max(best, s)
    return 12 * k * k * best
if __name__ == '__main__':
    one = lambda t: np.ones_like(t)
    FAM = {'halves, equal masses': (one, (lambda t: .5 * one(t), lambda t: .5 * one(t)), (lambda t: t / 2, lambda t: .5 + t / 2), (lambda t: .5 * one(t), lambda t: .5 * one(t))),
           'opposite directions, unequal masses': (lambda t: 1 + t, (lambda t: .9 - .5 * t, lambda t: .1 + .3 * t), (lambda t: .2 * t + .2 * t ** 2, lambda t: 1 - .6 * t), (lambda t: .2 + .4 * t, lambda t: .6 * one(t))),
           'almost one value': (one, (lambda t: .98 * one(t), lambda t: .02 * one(t)), (lambda t: .97 * t, lambda t: .98 + .02 * t), (lambda t: .97 * one(t), lambda t: .02 * one(t)))}
    for name, f in FAM.items():
        r = [smooth(name, *f, k) for k in (10, 40, 160)]; print(f'{name}: 12 k^2 loss at k=10, 40, 160: ' + ' '.join(f'{x[0]:.4f}' for x in r) + f', predicted {r[0][1]:.4f}', flush=True); assert abs(r[-1][0] / r[-1][1] - 1) < .03 and r[0][1] <= 1
    V = {k: 12 * k * k * game(k, g) for k, g in ((1, 60), (2, 120), (3, 60), (4, 24))}; print('12 k^2 V_k on a grid:', {k: round(float(v), 3) for k, v in V.items()}, flush=True)
    J = [(L, N, k, s, 9) for N, k in ((4, 2), (6, 2), (6, 3), (8, 3)) for L in (1, 2, 3) for s in (0, 1)]
    with Pool(4) as pool: R = pool.map(climb, J, chunksize=1)
    for i in range(0, len(J), 2): L, N, k = J[i][:3]; b = max(R[i:i + 2]); print(f'k={k}, {N} groups, {L} inner values: largest 12 k^2 loss found {b:.3f} (V_k gives {V[k]:.3f})', flush=True); assert b <= V[k] + 1e-6
