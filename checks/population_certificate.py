"""Certificates for populations, on random problems with a known answer. The certified bound must lie above the true maximum over blends.
Also checks the influence of one person and the sum of squares against brute force, and that damaged certificates are refused."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
import numpy as np
from population_certificate import matrices, noise, smallest, certificate
from exact_certificate import wins
rng = np.random.default_rng(16); t0 = time.time()
def valid(TA, TB, l, t, c):                                    # the finite check, written independently of the search
    n, L, N, d = c; K = len(n); _, P, U = matrices(TA, TB)
    return min(d) >= 0 and all(N[i][j] >= 0 and 2 * N[i][j]**2 >= noise(n, i, j) * l and t * P[i][j] - U[i][j] == sum(d[r] * L[i][r] * L[j][r] for r in range(K)) + N[i][j] for i in range(K) for j in range(K))
def truth(pa, pb, W):                                         # AUROC difference of the population tables on blends W
    f = lambda p: np.einsum('wi,wj,ij->w', W, W, p[0] @ (np.cumsum(p[1], 1) - p[1] / 2).T); r = W @ pa[0].sum(1); return (f(pb) - f(pa)) / (r * (1 - r))
gap, refused, below = [], 0, 0
for rep in range(60):
    K, q = int(rng.integers(2, 6)), int(rng.integers(3, 8)); n = np.exp(rng.uniform(np.log(300), np.log(300000), K)).astype(int); joint = rng.dirichlet(np.full(2 * q * q, .3), K)
    x = joint.reshape(K, 2, q, q); pa, pb = x.sum(3).transpose(1, 0, 2), x.sum(2).transpose(1, 0, 2)
    c = np.array([rng.multinomial(n[g], joint[g]) for g in range(K)]).reshape(K, 2, q, q); TA, TB = tuple(c.sum(3).transpose(1, 0, 2)), tuple(c.sum(2).transpose(1, 0, 2))
    W = np.vstack([np.eye(K), rng.dirichlet(np.ones(K), 4000), rng.dirichlet(np.full(K, .3), 4000)]); top = truth(pa, pb, W).max(); l = F(int(np.ceil(np.log(K * (K + 1) * 20) * 100)), 100); b = smallest(TA, TB, l)
    if b > .999: continue                                      # no information at this size
    t = F(int(np.ceil((b + .001) * 10000)), 10000); cert = certificate(TA, TB, l, t); assert cert and valid(TA, TB, l, t, cert)
    below += float(t) < top; gap.append(float(t) - top)
    m, L, N, d = cert; N2 = [r[:] for r in N]; N2[0][0] += F(1, 10**6); refused += not valid(TA, TB, l, t, (m, L, N2, d)); refused += not valid(TA, TB, l, t - F(1, 100), cert)
print(f'{len(gap)} problems: bound below the true maximum {below} times; distance median {np.median(gap):.3f}, least {min(gap):.3f}; damaged certificates refused {refused} of {2 * len(gap)}'); assert below == 0 and refused == 2 * len(gap)
worst = 0                                                     # influence of one person, both groups small, t = 1 and -1
for rep in range(20000):
    g, h = (3, 4) if rep % 2 else (4, 4); same = rep % 2 == 0; t = rng.choice([-1, 1]); X = rng.integers(0, [2, 3, 3], (g, 3)); Y = X if same else rng.integers(0, [2, 3, 3], (h, 3))
    cr = lambda a, b: (a > b) + (a == b) / 2
    k = lambda u, v: (u[0] > v[0]) * (cr(u[2], v[2]) - cr(u[1], v[1]) - t) + (v[0] > u[0]) * (cr(v[2], u[2]) - cr(v[1], u[1]) - t)
    av = lambda A, B: sum(k(u, v) for u in A for v in B) / (g * h - (g if same else 0)); X2 = X.copy(); X2[0] = rng.integers(0, [2, 3, 3]); lim = 4 / g if same else 2 / g
    worst = max(worst, abs(av(X2, X2 if same else Y) - av(X, Y)) / lim)
print(f'influence of one person: at most {worst:.3f} of the bound'); assert worst <= 1 + 1e-12; print(f'{time.time() - t0:.0f}s')
