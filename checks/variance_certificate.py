"""The variance bound and its certificates, against exact enumeration and problems with a known answer.
1. exp(x - c(a) x^2) <= 1 + x for x >= -a.  2. The exponential moment of two small samples, by enumerating all of them.
3. Random populations: the certified bound must lie above the true maximum over blends."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from itertools import product
from math import ceil
import numpy as np
from variance_certificate import curb, kernels, make_plan, ceilings, solve
rng = np.random.default_rng(17); t0 = time.time()
gap = min((1 + x - np.exp(x - curb(a) * x * x)).min() for a in np.linspace(0, .97, 98) for x in [np.concatenate([np.linspace(-a, 0, 400), np.linspace(0, 30, 3000)])]); print(f'inequality in one variable: least slack {gap:.1e}'); assert gap > -1e-12

ratios = []
for rep in range(400):
    v = int(rng.integers(2, 4)); n, m = int(rng.integers(1, 5)), int(rng.integers(1, 5)); k = rng.uniform(-1, 1, (v, v)) if rep % 2 else rng.choice([-1., 0, 1], (v, v)); mu, nu = rng.dirichlet(np.ones(v)), rng.dirichlet(np.ones(v))
    s = float(rng.uniform(.05, 1)); th = float(rng.uniform(.05, .8)) * min(n, m); ze = float(rng.uniform(.05, 1)); a2 = th / m; c2 = curb(a2); be = c2 * th**2 / m
    for _ in range(300): a1 = min((th + 2 * be) / n, .999); ka = 4 * curb(a1) * be * (1 + 1 / ze) * s / n; be = c2 * th**2 / m / max(1 - ka, 1e-9)
    if (th + 2 * be) / n >= .99 or ka >= .99: continue
    al = curb(a1) * (1 + ze) * th**2 / n; X = np.array(list(product(range(v), repeat=n))); Y = np.array(list(product(range(v), repeat=m))); kk = k[X[:, None, :, None], Y[None, :, None, :]]      # samples x, samples y, i, j
    G = th * kk.mean((2, 3)) - al * (kk.mean(3)**2).mean(2) - be * (kk.mean(2)**2).mean(2); keep = (kk**2).mean((2, 3)) <= s; ratios.append(float(mu[X].prod(1) @ (np.exp(G) * keep) @ nu[Y].prod(1) / np.exp(th * (mu @ k @ nu))))
print(f'exponential moment of two samples: {len(ratios)} cases enumerated, largest value {max(ratios):.4f} of the bound'); assert len(ratios) > 60 and max(ratios) <= 1 + 1e-12

def truth(P, k, W): U = np.einsum('gz,zy,hy->gh', P[:, 0], k, P[:, 1]); M = np.outer(P[:, 0].sum(1), P[:, 1].sum(1)); return np.einsum('wg,wh,gh->w', W, W, U) / np.einsum('wg,wh,gh->w', W, W, M)
gaps, none, above = [], 0, 0; ts = (F(-1, 5), F(3, 5))
for rep in range(60):
    K, q = int(rng.integers(2, 6)), int(rng.integers(3, 6)); k = kernels(q); k2 = np.rint(2 * k).astype(np.int64); base = rng.dirichlet(np.full(2 * q * q, .5)); P = np.array([.7 * base + .3 * rng.dirichlet(np.full(2 * q * q, .5)) for _ in range(K)]).reshape(K, 2, q * q)
    n = np.exp(rng.uniform(np.log(500), np.log(200000), (K, 2))).astype(int); sizes = [tuple(int(x) for x in v) for v in n]; early = np.array([rng.multinomial(4000, p.ravel()) / 4000 for p in P]).reshape(P.shape)     # an earlier sample for the plan
    T = np.array([[rng.multinomial(n[g, c], P[g].ravel()).reshape(2, q * q) for c in (0, 1)] for g in range(K)])
    try: plan, _ = make_plan(early, sizes, ts, F(1, 20), k); r = solve(ceilings(T, sizes, ts, plan, k2), 12)
    except ValueError: r = None
    if r is None: none += 1; continue
    W = np.vstack([np.eye(K), rng.dirichlet(np.ones(K), 4000), rng.dirichlet(np.full(K, .3), 4000)]); g = float(ts[0]) + r * float(ts[1] - ts[0]) - truth(P, k, W).max(); gaps.append(g); above += g < 0
print(f'{len(gaps)} random problems with a certificate, {none} without: bound below the true maximum {above} times; distance median {np.median(gaps):.3f}, least {min(gaps):.3f}'); assert above == 0; print(f'{time.time() - t0:.0f}s')
