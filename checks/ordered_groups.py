"""Ordered groups. List the groups so that g -> F_g(s) has total variation TV(s) along the list. With m = k - 1 random levels (theta + j) / m and the running weights W_g of w, let R send
W_g to the nearest of 0, the levels and 1, and v_g = R(W_g) - R(W_(g-1)). Claims: v is a blend of at most k groups, and the mean of |F_v - F_w|^2 over theta is at most (int TV^2) / (12 m^2).
If the laws of B increase in the likelihood ratio order, TV <= 1 also after the tilt, and the gap is at most 1 / (6 (k-1)^2 - 2).
Part 1: random ordered families with many overlapping values, and random families with a computed TV. Part 2: the whole gap for calibrated families, best sparse blend by search over supports."""
import itertools, sys
import numpy as np
sys.path.insert(0, 'study')
from blend_audit import improve, search
rng = np.random.default_rng(0)
def sample(w, th, m):
    W = np.cumsum(w)[:-1]; L = np.r_[0, (th + np.arange(m)) / m, 1]; R = L[np.abs(W[:, None] - L[None]).argmin(1)]; return np.diff(np.r_[0, R, 1])
worst = 0; T = (np.arange(2000) + .5) / 2000
for trial in range(300):
    n, L, k = int(rng.integers(3, 40)), int(rng.integers(2, 25)), int(rng.integers(2, 9)); x = np.sort(rng.random(L)); d = np.diff(np.r_[x, 1]); w = rng.dirichlet(np.full(n, rng.choice([.2, 1, 5])))
    if trial % 2: c = np.sort(rng.normal(0, 6, n)); base = rng.dirichlet(np.ones(L)); M = base * np.exp(np.outer(c, x)); M /= M.sum(1, keepdims=True)          # likelihood ratio order
    else: M = rng.dirichlet(np.ones(L), n)
    F = np.cumsum(M, 1); TV = np.abs(np.diff(F, axis=0)).sum(0); bound = (TV ** 2 * d).sum() / (12 * (k - 1) ** 2); V = np.array([sample(w, t, k - 1) for t in T]); assert V.min() >= 0 and abs(V.sum(1) - 1).max() < 1e-12 and ((V > 0).sum(1) <= k).all()
    e = (((V - w) @ F) ** 2 @ d).mean(); worst = max(worst, e / bound)
    if trial % 2: assert TV.max() <= 1 + 1e-12
print(f'300 families: mean squared distance over the bound at most {worst:.3f}'); assert worst <= 1.001
top = {}
for trial in range(80):
    # B is almost one point per group, or a bunch of overlapping points; A knows a little more: every score s of B moves to s - d or s + d
    n, k = 10, int(rng.integers(3, 5)); x = np.linspace(.1, .9, 33); c = np.linspace(.12, .88, n) + rng.normal(0, .01, n); c.sort(); B = np.exp(-(x - c[:, None]) ** 2 / (2 * rng.choice([.012, .03, .06]) ** 2)); B /= B.sum(1, keepdims=True); p = B @ x
    assert (np.diff(np.cumsum(B, 1), axis=0) <= 1e-12).all(); d = rng.choice([.002, .005, .01, .02, .04]); ya = np.r_[x - d, x + d]; A = np.c_[B, B] / 2; S = lambda M, y: M @ np.abs(y[:, None] - y) @ M.T
    U = (S(B, x) - S(A, ya)) / 4; P = (np.outer(p, 1 - p) + np.outer(1 - p, p)) / 2; best = search(U, P)[0]; few = max(max(improve(U[np.ix_(I, I)], P[np.ix_(I, I)], q)[0] for q in (np.full(k, 1 / k), rng.dirichlet(np.ones(k)))) for I in itertools.combinations(range(n), k))
    r = (best - few) * (6 * (k - 1) ** 2 - 2); top[k] = max(top.get(k, 0), r); assert r <= 1
print('80 calibrated problems with likelihood ratio order, 10 groups: gap over the bound 1 / (6(k-1)^2 - 2), largest', {k: round(float(v), 3) for k, v in sorted(top.items())}); assert min(top.values()) > .05
