"""Explicit orders for the reversals with the logarithm (Theorem rates (b)).

Part 1: Lemma bothways. For the orders r -> j*r mod p, 1 <= j <= t, read forwards and backwards, the squares of the sums over the last places add up to at least (t+1)^2/(4 pi^2+2) |z|^2, for all real z.
Part 2: the family of the proof. The concordance is computed from the scores and compared with the formula for the pairs won. All event rates are in the claimed range.
Part 3: least eigenvalue of the mean form of the visits against the proved bound, the win on the uniform blend against the proved one, and a search for a blend of at most n/2 groups on which B wins.
"""
import numpy as np
rng = np.random.default_rng(0); C = 4 * np.pi ** 2 + 2

def is_prime(x): return x > 1 and all(x % d for d in range(2, int(x ** .5) + 1))
def next_prime(x):
    x += 1
    while not is_prime(x): x += 1
    return x

low = np.inf
for p in (2, 3, 5, 7, 11, 31, 61, 127, 251):
    for t in sorted({1, 2, 3, (p - 1) // 4, (p - 1) // 2, p - 1}):
        if not 1 <= t < p: continue
        F = np.zeros((p, p))
        for j in range(1, t + 1):
            rk = np.empty(p, int); rk[(j * np.arange(p)) % p] = np.arange(p)
            for r in (rk, p - 1 - rk): F += np.minimum.outer(r, r) + 1
        low = min(low, np.linalg.eigvalsh(F)[0] / (t + 1) ** 2)
print(f"lemma: least eigenvalue at least {low:.3f} (t+1)^2, proved {1 / C:.3f}"); assert low > 1 / C

def family(a, m, J):
    """centres, half-widths and shifts of all groups at all visits, and the constants of the proof"""
    N = 32 * 2 ** a * m; J1 = min(J, N); size = []; pos = 0; assert m >= 2 and J >= 64 * 2 ** a
    for i in range(a):
        q = next_prime(2 ** i * m); assert q <= 2 ** (i + 1) * m; u = N // q; t = J1 // (2 * u); assert 1 <= t < q and 2 * t * u <= J; size.append((q, u, t, pos, 2. ** -i / 8)); pos += u * q
    n = pos; assert a * N / 2 < n <= a * N; l = 4 * m / n; c = np.full((J, n), l); H = np.zeros((J, n)); y = np.zeros((J, n))
    for v in range(J):
        for q, u, t, p0, W in size:
            s, turn = v % u, (v // u) % (2 * t); o = p0 + s * q + ((turn // 2 + 1) * np.arange(q)) % q
            if turn % 2: o = o[::-1]
            c[v, o] = 3 * W; H[v, o] = W; y[v, o] = W / q * (np.arange(q) + 1)
    return n, N, J1, l, c, H, y

def won(x, b, v):
    """pairs won and pairs, from the values x and masses b of the groups"""
    x = x.ravel(); w = (v[:, None] * b).ravel(); o = np.argsort(x, kind="stable"); x, w = x[o], w[o]; P = x * w; Q = (1 - x) * w
    cut = np.flatnonzero(np.r_[True, np.diff(x) > 1e-13]); P, Q = np.add.reduceat(P, cut), np.add.reduceat(Q, cut)
    return P @ (np.cumsum(Q) - Q / 2), P.sum() * Q.sum()

worst = np.inf
for a, m, J in [(1, 2, 128), (1, 3, 200), (2, 2, 256), (2, 2, 700), (3, 2, 512)]:
    n, N, J1, l, c, H, y = family(a, m, J); M = np.zeros((n, n))
    for v in range(J):
        for z in np.unique(c[v]):
            o = np.flatnonzero(c[v] == z)
            if z > 2 * l: M[np.ix_(o, o)] += np.minimum.outer(y[v, o], y[v, o]) / J
    w = np.ones(n) / n; p = M @ w; V = w @ p; kappa = m * J1 / (2688 * N ** 2); theta = kappa / (4 * n)
    assert p.max() <= l / 16 + 1e-15 and theta <= l / 16; e2 = 1 / 16 - (V + theta) / (2 * l); lev = 1 / 4 + 4 * (p - V) / (2 * l); assert lev.min() >= 0 and lev.max() <= .5 and 0 <= e2 <= .25
    form = lambda v: 2 * l * ((v @ lev) ** 2 - e2) - v @ M @ v; assert abs(form(w) - theta) < 1e-12
    rate = 3 / 4 * l + c / 2; assert rate.min() >= 1 / (8 * a * 2 ** a) and rate.max() <= .5
    E = 2 * l * (np.outer(lev, lev) - e2) - M; k = n // 2; best = -np.inf; top = np.linalg.eigh(E)[1][:, ::-1]
    for S in [rng.permutation(n)[:k] for _ in range(6)] + [np.arange(k), np.arange(n - k, n), np.arange(0, n, 2)[:k]] + [np.argsort(top[:, i])[:k] for i in range(4)]:
        v = np.zeros(n); v[S] = 1 / k; Ev = E @ v
        for _ in range(300):
            T = np.flatnonzero(v); i, j = T[np.argmin(Ev[T])], T[np.argmax(Ev[T])]; q = E[i, i] + E[j, j] - 2 * E[i, j]; s = Ev[j] - Ev[i]; st = min(v[i], s / -q if q < 0 else v[i])
            if st <= 1e-12 or i == j: break
            v[i] -= st; v[j] += st; Ev += st * (E[:, j] - E[:, i])
        if form(v) > best: best, vb = form(v), v.copy()
    mass = lambda f: np.stack([(.5 - f) / 2, f, (.5 - f) / 2, 0 * f + .25, 0 * f + .25], 1); gap = {}
    for name, v in (("w", w), ("v", vb)):
        tot = np.zeros(3)
        for r in range(J):
            zone = np.tile([l, 1.5 * l, 2 * l], (n, 1)); A = np.c_[zone, c[r] - H[r], c[r] + H[r]]; B = np.c_[zone, c[r] - H[r] + y[r], c[r] + H[r] - y[r]]
            wa, pa = won(A, mass(lev), v); wb, pb = won(B, mass(np.full(n, e2 ** .5)), v); assert abs(pa - pb) < 1e-12; tot += (wa, wb, pb)
        assert abs(16 * (tot[1] - tot[0]) / J - form(v)) < 1e-10; gap[name] = (tot[1] - tot[0]) / tot[2]
    least = np.linalg.eigvalsh(M)[0]; assert least >= kappa and best < 0; worst = min(worst, least / kappa); proved = J1 / (1032192 * a * N ** 2); assert gap["w"] >= proved
    print(f"a={a} n={n} J={J}: least eigenvalue {least / kappa:.0f} times the proved bound; on w B wins by {gap['w']:.2e}, proved {proved:.2e}; best blend found of n/2 groups: B wins by {gap['v']:.1e}", flush=True)
print(f"ok: scores agree with the formula, B wins on the uniform blend and on no blend found of at most n/2 groups; least eigenvalue at least {worst:.0f} times the proved bound")
