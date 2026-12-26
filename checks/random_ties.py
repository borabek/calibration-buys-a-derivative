"""Average precision without calibration, ties broken at random: order 1/k in both directions.
(1) the formula against direct simulation; (2) a reversal of order 1/k; (3) matched blends of at
most 8m+4 groups lose at most 16/(p m)."""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(13)

def j_rand(P, N):
    """p * AP: a positive sits at a uniform position inside its tie. Exact integral of (p+vP)/(c+vb)."""
    b = P + N; p = np.r_[0, np.cumsum(P)][:-1]; c = np.r_[0, np.cumsum(b)][:-1]
    out = 0.
    for s in np.flatnonzero(P > 0):
        if c[s] == 0: out += P[s] * P[s] / b[s]
        else:
            r = P[s] / b[s]
            out += P[s] * (r + (p[s] - r * c[s]) / b[s] * np.log1p(b[s] / c[s]))
    return out

P = np.array([.1, .05, .2, .02]); N = np.array([.02, .2, .11, .3]); n = 300_000; est = []
for _ in range(20):
    z = rng.choice(8, n, p=np.r_[P, N]); s, y = z % 4, z < 4
    y = y[np.lexsort((rng.random(n), s))]
    est.append((np.cumsum(y) / np.arange(1, n + 1))[y].mean())
f, se = j_rand(P, N) / P.sum(), np.std(est, ddof=1) / 20**.5
print(f"formula {f:.6f}  simulation {np.mean(est):.6f} +- {se:.6f}"); assert abs(f - np.mean(est)) < 4 * se

def gap(k, w):
    th = 1 / (64 * k); h = w / 4; o = 0 * h
    lay = lambda u, d, a, b: np.ravel(np.column_stack([np.r_[u, a], np.r_[d, b]]))
    JA = j_rand(lay(3 / 8 - th, th, h, o), lay(0, 1 / 8, o, h))
    JB = j_rand(lay(3 / 8, 0, h, o), lay(0, 1 / 8, h, o))
    return JB - JA
for k in (1, 2, 4, 8, 16):
    K = 64 * k; full, worst = gap(k, np.full(K, 1 / K)), -np.inf
    for tr in range(200):
        w = np.zeros(K); S = [np.arange(k), np.arange(K - k, K)][tr] if tr < 2 else rng.choice(K, k, replace=False)
        w[S] = 1 / k if tr % 3 < 2 else rng.dirichlet(np.ones(k)); worst = max(worst, gap(k, w))
    print(f"k={k}: k-group blends {k * worst:+.2e} (<= {-1 / 256:+.2e}), all groups {k * full:+.2e} (>= {1 / 1024:+.2e})")
    assert worst <= -1 / (256 * k) and full >= 1 / (1024 * k)

for m in (2, 4, 8, 16):
    big = grp = 0
    for _ in range(12):
        K, n = 160, 300; PG, NG = np.zeros((K, n)), np.zeros((K, n))
        for i in range(K):
            q = rng.dirichlet(np.ones(6)); at = rng.choice(n, 6)
            np.add.at(PG[i], at[:3], q[:3]); np.add.at(NG[i], at[3:], q[3:])
        w = rng.dirichlet(np.ones(K)); P, N = w @ PG, w @ NG
        d = np.floor(m * np.sqrt(np.minimum(np.r_[0, np.cumsum(P + N)], 1)) + 1e-12); key = d[:-1] + d[1:]
        M = np.array([Q[:, key == e].sum(1) for e in np.unique(key) for Q in (PG, NG)])
        r = linprog(rng.normal(size=K), A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs-ds"); assert r.success
        grp = max(grp, int((r.x > 1e-9).sum())); big = max(big, m * abs(j_rand(r.x @ PG, r.x @ NG) - j_rand(P, N)))
    print(f"m={m}: groups {grp} <= {4 * m + 2} (one score), m*|J gap| {big:.3f} <= 8"); assert big <= 8 and grp <= 4 * m + 2
print("all checks passed")
