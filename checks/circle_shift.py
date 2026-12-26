"""One more free number: compare F_v with F_w up to a constant.

After subtracting s, a distribution function on [0,1] closes up to a function on a circle.
Part 1: points. A random shift of k equal steps has mean squared distance exactly 1/(12k^2) from F_w, up to a constant.
Part 1b: groups in cyclic order. The same shift gives at most 1/(12k^2).
Part 2: any laws. The best blend of k groups has distance at most 1/(6k^2). In all families it is even at most 1/(12k^2), which is the conjecture.
Part 3: the ten groups for which points are not the worst case. Up to a constant they are harmless.
Part 4: calibrated problems. If D >= 0 bounds the win of B on k groups, the win on all is at most D + 1/(3k^2), at any event rates.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np

rng = np.random.default_rng(11); bad = 0


def check(name, ok, text):
    global bad
    bad += not ok
    print(('ok    ' if ok else 'FAILED'), name, text)


def gram(F, w, l, centred=True):
    D = F - w @ F
    if centred: D = D - (D @ l)[:, None]
    return (D * l) @ D.T


def least(G, k):
    """Least value of v'Gv over weights v on at most k groups, from all faces."""
    best = np.inf
    for j in range(1, k + 1):
        T = np.array(list(combinations(range(len(G)), j))); M = G[T[:, :, None], T[:, None, :]] + 1e-15 * np.eye(j)
        y = np.linalg.solve(M, np.ones((len(T), j, 1)))[..., 0]; s = y.sum(1); ok = (y >= 0).all(1) & (s > 0)
        if ok.any(): best = min(best, (1 / s[ok]).min())
    return best


# 1. points
worst = 0
for _ in range(200):
    k = rng.integers(1, 8); n = rng.integers(2, 12); l = rng.dirichlet(np.ones(n + 1)); u = np.concatenate([[0], np.cumsum(rng.dirichlet(np.ones(n)))]); u[-1] = 1
    t = (np.arange(4000) + .5) / 4000; steps = np.floor(k * u[None] - t[:, None]) + 1; e = (steps - (.5 - t[:, None])) / k - u
    worst = max(worst, abs((e**2 @ l).mean() * 12 * k * k - 1))
check('points: mean over the shift', worst < 1e-3, f'12k^2 times the mean differs from 1 by at most {worst:.1e}')

# 1b. groups in cyclic order: any laws whose distribution functions decrease along the list
worst = 0; most = 0
for _ in range(300):
    n = rng.integers(2, 12); k = rng.integers(1, 7); S = rng.integers(2, 12); w = rng.dirichlet(np.ones(n)); l = rng.dirichlet(np.ones(S)); a = rng.dirichlet(np.full(n, rng.choice([.1, .5, 2])), S)
    F = 1 - np.cumsum(np.hstack([np.zeros((S, 1)), a]), 1)[:, :n].T; W = np.cumsum(w); W[-1] = 1; t = (np.arange(2000) + .5) / 2000
    v = np.diff(np.hstack([np.zeros((2000, 1)), (np.floor(k * W - t[:, None]) + 1) / k])); D = (v - w) @ F; most = max(most, ((v > 1e-12).sum(1) - k).max())
    worst = max(worst, 12 * k * k * (((D - (D @ l)[:, None])**2) @ l).mean())
check('groups in order: mean over the shift', worst <= 1 + 1e-4 and most <= 0, f'12k^2 times the mean is at most {worst:.4f}; at most k groups used')

# 2. any laws
top = 0; topw = 0
for k, n, reps in ((1, 7, 400), (2, 9, 400), (3, 9, 200), (4, 10, 100)):
    for r in range(reps):
        S = rng.integers(3, 16); mass = rng.dirichlet(np.full(S, rng.choice([.03, .1, .3, 1])), n)
        if r % 2: mass = np.eye(S)[rng.integers(0, S, n)] * (1 - (z := rng.random((n, 1)) * (rng.random((n, 1)) < .4))) + z * np.eye(S)[rng.integers(0, S, n)]
        F = np.cumsum(mass, 1)[:, :-1]; F = np.hstack([np.zeros((n, 1)), F, np.ones((n, 1))]); l = rng.dirichlet(np.ones(F.shape[1])); w = rng.dirichlet(np.full(n, 3))
        top = max(top, 12 * k * k * least(gram(F, w, l), k))
check('any laws: distance of the best blend', top <= 1, f'12k^2 times it is at most {top:.4f} in 1100 families; proved: 2, conjectured: 1')

# 3. the ten groups with Q_3 > V_3, in exact fractions
gap = [24, 143, 88, 82, 69, 69, 63, 62, 59, 140, 201]; place = [0, 3, 4, 5, 6, 7, None, 8, 9, 11]; W = [Fr(a, 999) for a in (188, 24, 214, 21, 33, 27, 82, 27, 202, 181)]
F = [[Fr(int(i >= p)) if p is not None else Fr(29, 100) * (2 <= i < 10) + (i >= 10) for i in range(11)] for p in place]; L = [Fr(a, 1000) for a in gap]
f = np.array(F, float); l = np.array(L, float); w = np.array(W, float)
a, b = (108 * least(gram(f, w, l, c), 3) for c in (False, True))
check('ten groups', a > 1.641 and b < 1, f'108 times the distance is {a:.4f}, and {b:.4f} up to a constant')

# 4. calibrated problems, any rates
top = -9; wins = 0
for _ in range(700):
    k = rng.integers(1, 4); n = 7; S = 9; s = np.sort(rng.random(S)); s[0], s[-1] = 0, 1
    def law(p, c):
        m = rng.dirichlet(np.full(S, c)); q = m @ s; e = np.eye(S)
        return m * (p / q) + (1 - p / q) * e[0] if q > p else m * ((1 - p) / (1 - q)) + (1 - (1 - p) / (1 - q)) * e[-1]
    p = rng.uniform(.05, .95, n); cA, cB = rng.choice([.05, .2, 1], 2); A = np.array([law(x, cA) for x in p]); B = np.array([law(x, cB) for x in p]); d = np.diff(s)
    E = lambda M: (np.cumsum(M, 1)[:, :-1] * d) @ np.cumsum(M, 1)[:, :-1].T
    H = E(A) - E(B)                                             # 2p(1-p) Delta(v) = v'Hv, since both scores have the same mean
    def delta(V): r = V @ p; return ((V @ H) * V).sum(1) / (2 * r * (1 - r))
    V = rng.dirichlet(np.full(n, .4), 4000); full = max(delta(V).max(), delta(np.eye(n)).max())
    few = [np.eye(n)]
    for T in combinations(range(n), k):
        X = np.zeros((300, n)); X[:, T] = rng.dirichlet(np.full(k, .6), 300); few.append(X)
    D = max(0, max(delta(X).max() for X in few)); wins += full > 0; top = max(top, (full - D) * 3 * k * k)
check('calibrated problems', top <= 1, f'gain over k groups at most {top:.3f} of 1/(3k^2); B wins somewhere in {wins} of 700')
sys.exit(bad > 0)
