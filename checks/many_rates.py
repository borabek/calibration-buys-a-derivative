"""Follow-up with very different event rates in the groups: the hidden win is of order min(J log(2 + min(J, 1/rho)) / k^2, 1/k).

Part 1 builds the family of the lower bound and compares the closed form of its concordance with a direct count of pairs.
Part 2 takes random orders and follows the median eigenvalue of the form that a sparse blend loses. It must grow by the logarithm.
Part 3 draws families with extreme rates and compares the median eigenvalue of the rebalanced form with the upper bound.
Part 4 tests the bound 1/(2k), which holds at any rates, on those families.
"""
import sys
import numpy as np

rng = np.random.default_rng(20261224)
bad = 0


def check(name, ok, text):
    global bad
    bad += not ok
    print(('ok    ' if ok else 'FAILED'), name, text)


def conc(pos, neg, x):
    """Correctly ordered pairs of an event (weights pos) and a non-event (weights neg) at sorted values x."""
    c = np.cumsum(neg, axis=-1)
    return ((c - neg / 2) * pos).sum(-1)


# ---------------------------------------------------------------- part 1
def family(I, m, J, level):
    """Values and masses of B and A for every visit and group; blocks i = 0..I with m 2^i groups."""
    sizes = [m * 2**i for i in range(I + 1)]; n = sum(sizes); r0 = 8**-.5; out = []
    for _ in range(J):
        order = rng.permutation(n); pos = 0; B = [[] for _ in range(n)]; A = [[] for _ in range(n)]; blocks = []
        for i, ni in enumerate(sizes):
            lam = 2.0**(-i - 3); left = 2.0**(-i - 2); g = order[pos:pos + ni]; pos += ni
            x = (2 * np.arange(ni) + 1) / (2 * ni); beta2 = 1 / 12 + 1 / (24 * ni**2); lev = r0 + (x / 4 - x**2 / 8 - beta2) / r0
            assert lev.min() >= 0 and lev.max() <= .5
            e = (1 / 3 - beta2)**.5
            for q, gg in enumerate(g):
                B[gg] += [(left + lam * x[q] / 2, 1 / 6), (left + lam * (1 - x[q] / 2), 1 / 6), (left + lam, (.5 - e) / 3), (left + 1.5 * lam, 2 * e / 3), (left + 2 * lam, (.5 - e) / 3)]
                a = lev[q]
                A[gg] += [(left, (.5 - a) / 3), (left + lam / 2, 2 * a / 3), (left + lam, (.5 - a) / 3), (left + lam, 1 / 6), (left + 2 * lam, 1 / 6)]
            blocks.append((g, lam, beta2))
        z = 2.0**(-I - 3)
        for gg in range(n):
            B[gg] += [(z, 1 / 6), (2 * z, 1 / 6)]; A[gg] += [(z, (.5 - level) / 3), (1.5 * z, 2 * level / 3), (2 * z, (.5 - level) / 3)]
        out.append((B, A, blocks))
    return n, out


def direct(n, visits, v):
    """Numerator of the difference in concordance, and N(v), by counting pairs."""
    num = N = 0
    for B, A, _ in visits:
        c = []
        for S in (B, A):
            pts = np.array([(s, v[g] * w) for g in range(n) for s, w in S[g]]); vals, inv = np.unique(np.round(pts[:, 0], 13), return_inverse=True)
            w = np.bincount(inv, pts[:, 1]); c.append((conc(w * vals, w * (1 - vals), vals), (w * vals).sum()))
        assert abs(c[0][1] - c[1][1]) < 1e-12
        num += c[0][0] - c[1][0]; N += c[0][1] * (1 - c[0][1])
    return num, N


def closed(n, visits, v, I, level):
    """The same numerator from the squares of the block functions."""
    tot = 0
    for _, _, blocks in visits:
        for g, lam, beta2 in blocks:
            ni = len(g); x = (2 * np.arange(ni) + 1) / (2 * ni); r0 = 8**-.5; lev = r0 + (x / 4 - x**2 / 8 - beta2) / r0; y = v[g]
            tot += lam * ((y @ lev)**2 - y @ (np.minimum.outer(x, x) / 4) @ y - y.sum()**2 * (1 / 3 - beta2))
        tot += 2.0**(-I - 3) * level**2
    return tot / 18


worst = 0; drop = np.inf
for I, m, J in ((2, 2, 3), (3, 2, 2)):
    n, vis = family(I, m, J, .37); w = np.full(n, 1 / n); base = closed(n, vis, w, I, .37)
    for t in range(12):
        v = w if t == 0 else rng.dirichlet(np.full(n, .3)); a, N = direct(n, vis, v); worst = max(worst, abs(a - closed(n, vis, v, I, .37)))
        if t:
            d = v - w; q = sum(lam * d[g] @ (np.minimum.outer(*[(2 * np.arange(len(g)) + 1) / (2 * len(g))] * 2) / 4) @ d[g] for _, _, b in vis for g, lam, _ in b)
            drop = min(drop, 18 * (base - closed(n, vis, v, I, .37)) / q)
check('closed form', worst < 1e-12, f'largest error {worst:.1e}')
check('loss of a blend', drop >= 1 / 8, f'least loss is {drop:.3f} times the form, proved 1/8')

# ---------------------------------------------------------------- part 2
print('\n   n     J   I   n^2 / J times median eigenvalue / N(w)   the same over I')
ratio = []
for J, Is in ((64, (0, 1, 2, 3)), (256, (0, 1, 2, 3, 4)), (1024, (0, 2, 3, 4, 5))):
    for I in Is:
        m = max(2, 2 * round(500 / (2**(I + 1) - 1) / 2)); sizes = [m * 2**i for i in range(I + 1)]; n = sum(sizes); M = np.zeros((n, n))
        ker = [2.0**(-i - 3) * np.minimum.outer(*[(2 * np.arange(ni) + 1) / (2 * ni)] * 2) / 4 for i, ni in enumerate(sizes)]
        for _ in range(J):
            o = rng.permutation(n); p = 0
            for K in ker:
                g = o[p:p + len(K)]; M[np.ix_(g, g)] += K; p += len(K)
        P = np.eye(n) - 1 / n; e = np.linalg.eigvalsh(P @ M @ P); med = e[n // 2] / n  # zeta has squared length of order n and weights are zeta / n
        rate = sum(ni / n * 2.0**(-i - 2) * 1.5 * 2 / 3 for i, ni in enumerate(sizes)) + 2.0**(-I - 3) * 1.5 / 3; Nw = J * rate * (1 - rate)
        val = med / Nw * n * n / J; ratio.append((J, I, val)); print(f'{n:5d} {J:5d} {I:3d} {val:22.4f} {val / (I + 1):30.4f}')
r = {(J, I): v for J, I, v in ratio}
check('growth', r[1024, 5] > 2 * r[1024, 0] and r[256, 4] > 1.6 * r[256, 0], f'at J = 1024 six blocks give {r[1024, 5] / r[1024, 0]:.2f} times one block')

# ---------------------------------------------------------------- parts 3 and 4
def rates(kind, n):
    if kind == 'log-uniform':
        return 10**rng.uniform(-5, np.log10(.5), n)
    if kind == 'one group frequent':
        p = np.full(n, 1e-4); p[rng.integers(n)] = .5; return p
    if kind == 'halves':
        return np.where(rng.random(n) < .5, 1e-3, .5)
    return 1 / (1 + rng.permutation(n))


print('\n rates                 J    median eigenvalue over J log2(2 + J) / n^2    largest (draws) * k')
top = 0; topd = 0; n = 200
for kind in ('log-uniform', 'one group frequent', 'halves', 'one over rank'):
    for J in (1, 4, 16, 64):
        M = np.zeros((n, n)); Nw = 0; spread = 0; w = np.full(n, 1 / n)
        for _ in range(J):
            p = rates(kind, n); q = w @ p; c = (1 - q) / q; x = np.minimum(p * rng.uniform(.3, 1.7, n), .999); a = rng.uniform(.3, .7, n); y = np.clip((p - a * x) / (1 - a), 0, 1); x = (p - (1 - a) * y) / a
            s = np.concatenate([x, y]); mass = np.concatenate([a, 1 - a]); g = np.tile(np.arange(n), 2)
            def gram(s, mass, total):
                o = np.argsort(s); s, ms, gg = s[o], mass[o], g[o]; F = np.zeros((2 * n, n)); F[np.arange(2 * n), gg] = ms; F = np.cumsum(F, 0); L = np.diff(np.append(s, 1)); return (F * L[:, None]).T @ F
            til = c * s / (1 - s + c * s); mt = mass * (1 - s + c * s) / (2 * (1 - q)); G = gram(til, mt, None); u = q * (1 - q); Nw += u
            z = (1 - p) / (2 * (1 - q)) + p / (2 * q); z = z - z.mean(); M += 4 * u * G
            F2 = gram(s, mass, None); spread += np.trace(F2) / n - w @ F2 @ w
        P = np.eye(n) - 1 / n; med = np.linalg.eigvalsh(P @ M @ P)[n // 2] / n / Nw; a = med * n * n / (J * np.log2(2 + J)); d = spread / (2 * Nw)
        top = max(top, a); topd = max(topd, d); print(f' {kind:20s} {J:3d} {a:25.4f} {d:35.4f}')
check('upper bound', top < 1, f'largest ratio {top:.3f}')
check('draws', topd <= .5 + 1e-9, f'largest {topd:.3f}, proved 1/2')
sys.exit(1 if bad else 0)
