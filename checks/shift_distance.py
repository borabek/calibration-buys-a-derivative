"""Limits given by a distance to today's population (last proposition of the theory section in shifts.tex). Two tests that try to break it.
1  random vertices of the polytope in the proof: number of partly changed groups, distance to today, and the size of the change of the distribution function.
2  random calibrated problems: the largest win found within the distance against the largest one found among blends with at most k partly changed groups."""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
rng = np.random.default_rng(5); X = np.linspace(0, 1, 9); bad = 0

def groups(n):
    M = rng.dirichlet(np.full(9, .4), n); return M, M @ X

def cut(M, y, level):                       # row of values L_g with sum y_g L_g = level: the mass below a point, one atom divided for all groups alike
    c = np.concatenate([[0], np.cumsum(y @ M)]); i = min(np.searchsorted(c, level, 'right') - 1, 8); th = (level - c[i]) / (c[i + 1] - c[i]); return M[:, :i].sum(1) + th * M[:, i]

worst = 0; most = {}
for _ in range(3000):
    n = int(rng.integers(3, 12)); M, p = groups(n); w = rng.dirichlet(np.ones(n)); v = rng.dirichlet(np.ones(n)); v = w + rng.random() * (v - w); up, dn = np.maximum(v - w, 0), np.maximum(w - v, 0); s = up.sum(); m = int(rng.integers(0, 5))
    if s < 1e-3: continue
    Z = np.zeros(n); A = [np.r_[np.ones(n), Z], np.r_[Z, np.ones(n)]]
    for j in range(1, m + 1): A += [np.r_[cut(M, up, j * s / (m + 1)), Z], np.r_[Z, cut(M, dn, j * s / (m + 1))]]
    A = np.array(A); r = linprog(rng.normal(size=2 * n), A_eq=A, b_eq=A @ np.r_[up, dn], bounds=[(0, 1)] * n + [(0, x) for x in w], method='highs-ds')
    if r.status: bad += 1; continue
    a, b = r.x[:n], r.x[n:]; u = w + a - b; part = ((a > 1e-9) | ((b > 1e-9) & (b < w - 1e-9))).sum(); sup = np.abs(np.cumsum((u - v) @ M)).max() * (m + 1) / (2 * s); worst = max(worst, sup); most[m] = max(most.get(m, 0), int(part))
    bad += part > 2 * m + 2 or np.abs(u - w).sum() > 2 * s + 1e-9 or sup > 1 + 1e-7
print(f'1  3000 vertices: change of the distribution function at most {worst:.3f} of the bound; partly changed groups at most', ', '.join(f'{most[m]} (allowed {2 * m + 2})' for m in sorted(most)))

def auroc_diff(MA, MB, V):
    def h(M): F = np.cumsum(V @ M, 1)[:, :-1]; return (F ** 2).sum(1) / 8
    p = V @ (MB @ X); return (h(MA) - h(MB)) / np.maximum(2 * p * (1 - p), 1e-12), p * (1 - p)

top = 0
for _ in range(60):
    n = 5; MB, p = groups(n); MA = np.zeros((n, 9)); q = .05 * rng.random(n)       # A: weaker, the same means
    for g in range(n): MA[g] = MB[g]; i, j = sorted(rng.choice(9, 2, False)); t = .5 * min(MB[g, i], MB[g, j]); k = (i + j) // 2; MA[g, i] -= t; MA[g, j] -= t; MA[g, k] += 2 * t; e = (t * X[i] + t * X[j] - 2 * t * X[k]); MA[g, 8] += e; MA[g, 0] -= e
    if MA.min() < 0: continue
    w = rng.dirichlet(np.full(n, 3.)); tau = rng.uniform(.1, 1.)
    D = rng.dirichlet(np.full(n, .7), 40000); d = D - w; L = np.abs(d).sum(1); D = w + d * np.minimum(1, tau * rng.random(40000) ** .3 / L)[:, None]; full, pq = auroc_diff(MA, MB, D)
    few = []                                 # keep, remove, or change at most two groups
    for S in itertools.chain([()], *[itertools.combinations(range(n), r) for r in (1, 2)]):
        for R in itertools.product((0, 1), repeat=n - len(S)):
            u = np.zeros((200, n)); o = [g for g in range(n) if g not in S]; u[:, o] = w[o] * (1 - np.array(R)); rest = 1 - u.sum(1)
            if S: u[:, list(S)] = rest[:, None] * (rng.dirichlet(np.ones(2), 200) if len(S) == 2 else 1)
            few.append(u[(np.abs(u - w).sum(1) <= tau + 1e-12) & (np.abs(u.sum(1) - 1) < 1e-9)])
    Dk = auroc_diff(MA, MB, np.concatenate(few))[0].max(); r = ((full - Dk) * pq * 4 / (2 * tau ** 2)).max(); top = max(top, r); bad += r > 1
print(f'2  k = 2, random calibrated problems with 5 groups: the hidden win is at most {top:.4f} of the bound')
print('violations:', bad); sys.exit(bool(bad))
