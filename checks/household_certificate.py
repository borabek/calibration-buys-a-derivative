"""The bound for samples of households and its certificates, against exact enumeration and problems with a known answer.
1. The exponential moment of two small samples of units of different size, by enumerating all of them, on the event that the
ranges hold.  2. The same for the test of m.  3. Random populations with dependent household members: the certified bound must lie
above the true maximum over blends."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from itertools import product
import numpy as np, scipy.sparse as sp
from variance_certificate import curb, kernels, solve
from household_certificate import Unit, margins, predict, shares, make_plan, ceilings
rng = np.random.default_rng(18); t0 = time.time()

ratios, tests, held = [], [], []
for rep in range(1500):
    v = int(rng.integers(2, 4)); n, m = int(rng.integers(1, 5)), int(rng.integers(1, 5)); size = rng.integers(1, 4, v).astype(float); top = size.max(); k = np.outer(size, size) * (rng.uniform(-1, 1, (v, v)) if rep % 2 else rng.choice([-1., 0, 1], (v, v))); mu, nu = rng.dirichlet(np.ones(v)), rng.dirichlet(np.ones(v))
    M = float((np.abs(mu @ k) / size).max()); th = float(rng.uniform(.05, .8)) * min(n, m) / top**2; ze = float(rng.uniform(.05, 1)); a2 = th * M / m; La = float(rng.uniform(.2, .95)) * n / top; a1 = La / n; s = float(np.exp(rng.uniform(-4, 1))); ka = 4 * curb(a1 * top) * (1 + 1 / ze) * s / n
    if a2 * top >= .99 or ka >= .99: continue
    eta = curb(a2 * size) * th**2 / ((1 - ka) * m); ga = curb(a1 * size) * (1 + ze) * th**2 / n; X = np.array(list(product(range(v), repeat=n))); Y = np.array(list(product(range(v), repeat=m))); kk = k[X[:, None, :, None], Y[None, :, None, :]]     # samples x, samples y, i, j
    G = th * kk.mean((2, 3)) - (ga[X][:, None] * kk.mean(3)**2).mean(2) - (eta[Y][None] * kk.mean(2)**2).mean(2); flow = (np.abs(k[:, Y].mean(2)) / size[:, None]).max(0); keep = (th * flow + 2 * M * (eta[Y] * size[Y]**2).mean(1) <= La)[None] & ((eta[Y][None, :, None] * kk**2).mean((2, 3)) <= s)
    p = np.outer(mu[X].prod(1), nu[Y].prod(1)); held.append((p * keep).sum()); ratios.append(float((p * np.exp(G) * keep).sum() / np.exp(th * (mu @ k @ nu))))
    f = size * rng.uniform(-1, 1, v); th = float(rng.uniform(.05, .95)) * n / top; tests.append(float(mu[X].prod(1) @ np.exp(th * f[X].mean(1) - curb(th / n * top) * th**2 / n * (f[X]**2).mean(1)) / np.exp(th * (mu @ f))))
print(f'exponential moment of two samples: {len(ratios)} cases enumerated, ranges hold with probability above .5 in {sum(h > .5 for h in held)}, largest value {max(ratios):.4f} of the bound; one sample: largest {max(tests):.4f}'); assert sum(h > .5 for h in held) > 100 and max(ratios) <= 1 + 1e-12 and max(tests) <= 1 + 1e-12

def draw(prob, H, size, n):
    """n households by their pattern: H = members by kind"""
    i = np.repeat(np.arange(len(prob)), rng.multinomial(n, prob)); return sp.csr_matrix(H[i]), size[i]
gaps, none, above = [], 0, 0; ts = (F(-1, 5), F(3, 5)); c = 3
for rep in range(48):
    K, q = int(rng.integers(2, 5)), int(rng.integers(3, 5)); r = q * q; U = Unit(c, 'person' if rep % 2 else 'household'); k = kernels(q); J = 60; size = rng.integers(1, c + 1, J); like = rng.dirichlet(np.full(2 * r, .3), 6); H = np.array([rng.multinomial(s, like[rng.integers(6)]) for s in size]).astype(float)     # members of a household share a type
    base = rng.dirichlet(np.ones(J)); prob = np.array([.7 * base + .3 * rng.dirichlet(np.ones(J)) for _ in range(K)]); law = np.einsum('gx,x,xz->gz', prob, U.w[size - 1], H); law /= law.sum(1, keepdims=True)
    N = np.exp(rng.uniform(np.log(3000), np.log(60000), K)).astype(int); early = [draw(prob[g], H, size, 4000) for g in range(K)]; now = [draw(prob[g], H, size, N[g]) for g in range(K)]; join = lambda l: (sp.vstack([x for x, _ in l]).tocsr(), np.concatenate([s for _, s in l]), np.repeat(np.arange(K), [len(s) for _, s in l]))
    X8, n8, g8 = join(early); X, n, g = join(now); side = rng.permutation(len(n)) % 2; rows = [[np.flatnonzero((g == j) & (side == s)) for s in (0, 1)] for j in range(K)]; sizes = [tuple(len(v) for v in x) for x in rows]
    try: knobs, gates, _ = make_plan([(*predict(X8, n8, g8, shares(n8, g8, K, c), K, U, margins(k, float(t))), margins(k, float(t))) for t in ts], sizes, ts, F(1, 20), U); x = solve(ceilings(X, n, rows, ts, knobs, gates, U, k), 12)
    except (ValueError, AssertionError): x = None
    if x is None: none += 1; continue
    W = np.vstack([np.eye(K), rng.dirichlet(np.ones(K), 3000), rng.dirichlet(np.full(K, .3), 3000)]); A, B = law[:, :r], law[:, r:]; true = np.einsum('wg,wh,gh->w', W, W, A @ k @ B.T) / np.einsum('wg,wh,gh->w', W, W, np.outer(A.sum(1), B.sum(1))); d = float(ts[0]) + x * float(ts[1] - ts[0]) - true.max(); gaps.append(d); above += d < 0
print(f'{len(gaps)} random problems with a certificate, {none} without: bound below the true maximum {above} times; distance median {np.median(gaps):.3f}, least {min(gaps):.3f}'); assert above == 0 and len(gaps) > 24; print(f'{time.time() - t0:.0f}s')
