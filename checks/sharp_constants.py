"""Constants for the calibrated AUROC at outcome rate 1/2.
Family: 2n groups, x_i = i/(n+i) for i <= n and n/(3n-i) for i >= n. B gives the share q_i = 1/(2 max(x_i, 1-x_i)) of group i
the score x_i, the rest scores 0 and 1. A has values 0, 1/2, 1. On the equal blend B wins, and with n = 2(k+1)^2 every blend
of at most k groups falls short by at least 1/(12((k+1)^2 + 3/2)). Upper bound: shifted equal levels, 1/(12 p(1-p) m^2)."""
from fractions import Fraction as F
from itertools import combinations
import numpy as np

def family(n):
    X = [F(i, n + i) if i <= n else F(n, 3 * n - i) for i in range(2 * n + 1)]
    q = [F(n + i, 2 * n) if i <= n else F(3 * n - i, 2 * n) for i in range(2 * n)]
    L = [X[i + 1] - X[i] for i in range(2 * n)]
    b = [F(1, 2) - F((3 * n - i) * (3 * n - i - 1), 8 * n * n) if i >= n else F((n + i) * (n + i + 1), 8 * n * n) - F(1, 2) for i in range(2 * n)]
    phi = [[q[g] * ((g <= i) - (1 - X[g])) for i in range(2 * n)] for g in range(2 * n)]
    return X, q, L, b, phi
for n in (1, 2, 3, 5, 8):
    X, q, L, b, phi = family(n); R = range(2 * n)
    assert all(sum(phi[g][i] for g in R) / (2 * n) == b[i] for i in R)
    N = sum(L[i] * b[i] ** 2 for i in R); assert N == (7 - F(1, n * n)) / 96
    for g in R:
        u = 2 * q[g]; assert sum(L[i] * b[i] * phi[g][i] for i in R) == (u - 1) * (4 - u) / 16
    tight = 0
    for r in R:
        for s in range(r + 1, 2 * n + 1):
            S0, S1, S2 = (sum(L[i] * b[i] ** j for i in range(r, s)) for j in (0, 1, 2)); m = s - r
            gap = S2 - S1 ** 2 / S0 - F(m ** 3 - m, 192 * n ** 3); assert gap >= 0 and (gap == 0 or r < n < s); tight += gap == 0
    print(f"n={n}: blend, energy and products exact; piece bound holds for all pieces, equality on {tight}")

def auroc(x, P, N): return sum(P[s] * N[t] * (1 if x[s] > x[t] else F(1, 2) if x[s] == x[t] else 0) for s in range(len(x)) for t in range(len(x)) if P[s] and N[t]) / (sum(P) * sum(N))
n = 5; X, q, L, b, phi = family(n); N = (7 - F(1, n * n)) / 96; a0 = F(7, 20); K = 2 * n
a = [a0 + ((2 * q[g] - 1) * (4 - 2 * q[g]) / 16 - N) / a0 for g in range(K)]; assert all(0 <= v <= F(1, 2) for v in a)
rng = np.random.default_rng(3); xA = [F(0), F(1, 2), F(1)]; xB = X[:K] + [F(0), F(1)]
for t in range(8):
    v = [F(int(z)) for z in (np.ones(K) if t == 0 else rng.integers(0, 4, K))]; v = [z / sum(v) for z in v]
    bA = [sum(v[g] * z for g, z in enumerate(col)) for col in ([F(1, 2) - y for y in a], [2 * y for y in a], [F(1, 2) - y for y in a])]
    bB = [v[g] * q[g] for g in range(K)] + [sum(v[g] * (F(1, 2) - q[g] * (1 - X[g])) for g in range(K)), sum(v[g] * (F(1, 2) - q[g] * X[g]) for g in range(K))]
    d = auroc(xB, [x * m for x, m in zip(xB, bB)], [(1 - x) * m for x, m in zip(xB, bB)]) - auroc(xA, [x * m for x, m in zip(xA, bA)], [(1 - x) * m for x, m in zip(xA, bA)])
    f = [sum(v[g] * phi[g][i] for g in range(K)) for i in range(K)]
    assert d == 2 * (sum(v[g] * a[g] for g in range(K)) ** 2 - sum(L[i] * f[i] ** 2 for i in range(K)))
print("AUROC difference = 2(a_v^2 - |f_v|^2), exact on 8 blends")

for k in (1, 2, 3):
    n = 2 * (k + 1) ** 2; X, q, L, b, phi = family(n); K = 2 * n; N = float((7 - F(1, n * n)) / 96); a0 = .35
    u = 2 * np.array(q, float); a = a0 + ((u - 1) * (4 - u) / 16 - N) / a0; f = np.array(phi, float); L = np.array(L, float); assert a.min() >= 0 and a.max() <= .5
    Q = 2 * (np.outer(a, a) - (f * L) @ f.T); w = np.full(K, 1 / K); best = np.diag(Q).max()
    for r in range(2, k + 1):
        I = np.array(list(combinations(range(K), r))); M = np.zeros((len(I), r + 1, r + 1)); M[:, :r, :r] = 2 * Q[I[:, :, None], I[:, None, :]]; M[:, :r, r] = M[:, r, :r] = 1
        z = np.linalg.solve(M + 1e-13 * np.eye(r + 1), np.r_[np.zeros(r), 1][None, :, None].repeat(len(I), 0))[:, :r, 0]; ok = (z >= 0).all(1); z, I = z[ok], I[ok]
        best = max(best, np.einsum("ti,tij,tj->t", z, Q[I[:, :, None], I[:, None, :]], z).max())
    low = 1 / (12 * ((k + 1) ** 2 + 1.5)); gap = w @ Q @ w - best; print(f"k={k}, {K} groups: B wins by {w@Q@w:.4f}, gap {gap:.5f} >= {low:.5f}; earlier bound {2/27/((k+1)**2+1.5):.5f}"); assert gap >= low

worst = 0
for _ in range(200):
    n = 40; x = np.sort(rng.random(n)); m = int(rng.integers(1, 9)); z = np.cumsum(rng.dirichlet(np.ones(n) * rng.choice([.05, 1, 20]))); dt = np.diff(np.r_[x, 1])
    th = (np.arange(2000) + .5) / 2000; y = (m * z[None, :] - th[:, None]) % 1; cost = (y * (1 - y)) @ dt / m ** 2
    assert abs(cost.mean() - dt.sum() / (6 * m * m)) < 1e-5; worst = max(worst, cost.min() * 6 * m * m)
print(f"shifted levels: the mean cost is 1/(6 m^2), best shift at most {worst:.3f} of it"); assert worst <= 1
print("all checks passed")
