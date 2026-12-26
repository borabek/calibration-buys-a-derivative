"""Discounted gain E[Y D(U)] for calibrated scores, ties broken at random.
(1) the level formula D(1)p + int gain(level(t)) dt; (2) the bound |difference| <= (D(0)-D(1)) sup|gain
difference|, also for discounts with jumps; (3) matched blends lose at most 3(D(0)-D(1))/m^2 per score;
(4) a reversal of order 1/k^2 for every discount whose slope lies between c1 and R c1."""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(5)
class Disc:
    """Discount with its primitive F and slope bounds."""
    def __init__(s, name, D, F, c1=None, c2=None): s.name, s.D, s.F, s.c1, s.c2 = name, D, F, c1, c2
def step(at, h):
    at, h = np.array(at), np.array(h)
    return Disc("steps", lambda u: (h * (np.asarray(u)[..., None] < at)).sum(-1), lambda u: (h * np.minimum(np.asarray(u)[..., None], at)).sum(-1))
DS = [Disc("1-u", lambda u: 1 - np.asarray(u), lambda u: u - np.asarray(u)**2 / 2, 1, 1),
      Disc("1/(1+u)", lambda u: 1 / (1 + np.asarray(u)), lambda u: np.log1p(u), .25, 1),
      Disc("exp(-2u)", lambda u: np.exp(-2 * np.asarray(u)), lambda u: -np.exp(-2 * np.asarray(u)) / 2, 2 * np.exp(-2), 2),
      step([.05, .3, .31, .8], [2., .5, 1., .25])]
cum = lambda b: np.r_[0, np.cumsum(b)]
def dg(d, x, b): return (x * np.diff(d.F(cum(b)))).sum()
def gain(x, b, u): return np.interp(u, cum(b), cum(x * b))

big = 0
for d in DS:
    top, bot = float(d.D(np.array(0.))), float(d.D(np.array(1.)))
    for _ in range(30):
        x, b, x2, b2 = np.sort(rng.random(9))[::-1], rng.dirichlet(np.ones(9)), np.sort(rng.random(7))[::-1], rng.dirichlet(np.ones(7))
        x2 = x2 * (x @ b) / (x2 @ b2) if (x @ b) < (x2 @ b2) else x2; x = x * (x2 @ b2) / (x @ b)
        t = (np.arange(4000) + .5) / 4000 * (top - bot) + bot; lo, hi = np.zeros(4000), np.ones(4000)
        for _ in range(45):
            mid = (lo + hi) / 2; up = d.D(mid) >= t; lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
        big = max(big, abs(bot * (x @ b) + (top - bot) * gain(x, b, lo).mean() - dg(d, x, b)))
        us = np.unique(np.r_[cum(b), cum(b2)]).clip(0, 1)
        sup = np.abs(gain(x, b, us) - gain(x2, b2, us)).max()
        assert abs(dg(d, x, b) - dg(d, x2, b2)) <= (top - bot) * sup + 1e-12
print(f"level formula, largest error {big:.1e}"); assert big < 1e-3

for m in (2, 4, 8, 16):
    worst = 0
    for _ in range(9):
        K, n = 160, 300; x = np.sort(rng.random(n))[::-1]; Q = np.zeros((K, n))
        for i in range(K): np.add.at(Q[i], rng.choice(n, 6), rng.dirichlet(np.ones(6)))
        w = rng.dirichlet(np.ones(K)); b = w @ Q; c = np.floor(m * np.sqrt(cum(b).clip(0, 1)) + 1e-12)
        key = c[:-1] + c[1:] + m - np.floor(m * x)
        M = np.array([(Q * f)[:, key == e].sum(1) for e in np.unique(key) for f in (np.ones(n), x)])
        r = linprog(rng.normal(size=K), A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs"); assert r.success
        for d in DS: worst = max(worst, m * m * abs(dg(d, x, r.x @ Q) - dg(d, x, b)) / float(d.D(np.array(0.)) - d.D(np.array(1.))))
    print(f"m={m}: m^2 |difference| / (D(0)-D(1)) = {worst:.3f} <= 3"); assert worst <= 3

for d in DS[:3]:
    R = int(np.ceil(d.c2 / d.c1 - 1e-12))
    for k in (1, 2, 4, 8):
        K = 4 * k * R * R; a = 1 / (32 * K); s = a / (2 * R * k); ctr = np.r_[.75, .5 - (8 * np.arange(K) + 4) * a]
        def lead(w):
            mu = np.repeat(np.r_[1, w] / 4, 2); v = lambda p, q: np.ravel(np.column_stack([ctr + np.r_[p, np.full(K, q)], ctr - np.r_[p, np.full(K, q)]]))
            edge = np.diff(d.F(cum(mu))); return ((v(2 * s, a) - v(s, 2 * a)) * edge).sum()
        full, worst = lead(np.full(K, 1 / K)), -np.inf
        for tr in range(200):
            w = np.zeros(K); S = [np.arange(k), np.arange(K - k, K)][tr] if tr < 2 else rng.choice(K, k, replace=False)
            w[S] = 1 / k if tr % 3 < 2 else rng.dirichlet(np.ones(k)); worst = max(worst, lead(w))
        lo, hi = -d.c1 / (4096 * R**2), d.c1 / (8192 * R**3)
        print(f"{d.name}, k={k}: k^2*lead on k groups {k*k*worst:+.2e} (<= {lo:+.2e}), all groups {k*k*full:+.2e} (>= {hi:+.2e})")
        assert k * k * worst <= lo * (1 - 1e-6) + 1e-12 and k * k * full >= hi * (1 - 1e-6) - 1e-12
print("all checks passed")
