"""Equal parts and visits. J visits, at visit j the groups have B at one point, in random or cyclic orders; D^2 = mean over visits of |F_v - F_w|^2, w uniform.
Part 1: halving with signs found by local search, 3 cyclic orders of the ternary tree: k^2 D^2 against log k and (log k)^2. Part 2: free weights, removal of groups along sign vectors, J random orders: k^2 D^2 / J.
Part 3: the smallest k^2 D^2 / J over blends of k of 2k groups, lower bound from the smallest eigenvalue on vectors of sum zero (value of the form times 1 / (4k)). All searches give upper bounds for the best blend."""
import numpy as np
rng = np.random.default_rng(0)
def gram(orders, n):
    """matrix of the form z -> mean over visits of |sum z_g F_g|^2 with F_g = 1{s >= (rank + 1/2) / n}, for z of any sum"""
    G = np.zeros((n, n))
    for o in orders: x = (o + .5) / n; G += 1 - np.maximum(x[:, None], x)
    return G / len(orders)
def signs(G, tries=6):
    """balanced signs with a small value of the form, exchange search"""
    m = len(G); best = (np.inf, None)
    for _ in range(tries):
        e = rng.permutation(np.r_[np.ones(m // 2), -np.ones(m // 2)]); h = G @ e
        for _ in range(20 * m):
            a, b = np.flatnonzero(e > 0), np.flatnonzero(e < 0); g = -4 * h[a][:, None] + 4 * h[b][None] + 4 * (np.diag(G)[a][:, None] + np.diag(G)[b][None] - 2 * G[np.ix_(a, b)]); i, j = np.unravel_index(g.argmin(), g.shape)
            if g[i, j] > -1e-12: break
            h += -2 * G[:, a[i]] + 2 * G[:, b[j]]; e[a[i]], e[b[j]] = -1, 1
        best = min(best, (e @ G @ e, e), key=lambda t: t[0])
    return best[1]
def cyclic(h):
    d = np.stack([(np.arange(3 ** h) // 3 ** i) % 3 for i in range(h)][::-1], 1); return [((d + s) % 3) @ (3 ** np.arange(h)[::-1]) for s in range(3)]
if __name__ == '__main__':
    for h in (3, 4, 5, 6):
        n = 3 ** h; G = gram(cyclic(h), n); idx = np.arange(n); k = n // 2; e = signs(G[1:, 1:], 3 if h > 5 else 8); v = np.r_[0, (e + 1) / 2]; v /= v.sum(); z = v - 1 / n; D = z @ G @ z; print(f'cyclic orders, {k} of {n} groups with equal parts: k^2 D^2 = {k * k * D:.3f}, over log k {k * k * D / np.log(k):.3f}, over its square {k * k * D / np.log(k) ** 2:.3f}', flush=True); r = k * k * D / np.log(k) ** 2; assert h == 3 or r < last; last = r   # it must fall
    for J in (1, 4, 16, 64):
        row = []
        for k in (32, 64, 128):
            n = 4 * k; G = gram([rng.permutation(n) for _ in range(J)], n); v = np.full(n, 1 / n)
            while (s := np.flatnonzero(v > 1e-12)).size > k:                       # move along the direction of least error inside the zero-sum vectors on s until a weight vanishes
                A = G[np.ix_(s, s)] * np.outer(v[s], v[s]) + np.outer(v[s], v[s]) * 10; l, Q = np.linalg.eigh(A); u = v[s] * Q[:, 0]; u -= v[s] * u.sum(); t = min((-v[s][u < 0] / u[u < 0]).min(), (v[s][u > 0] / u[u > 0]).min()); a = v[s] + t * u; b = v[s] - t * u; a = a if a.min() < 1e-12 else b; v[s] = np.maximum(a, 0); v /= v.sum()
            z = v - 1 / n; row.append(k * k * (z @ G @ z) / J); assert (v > 1e-12).sum() <= k and row[-1] < 1 / 12 + 1e-9
        low = []
        for k in (32, 64, 128): n = 2 * k; G = gram([rng.permutation(n) for _ in range(J)], n); C = np.eye(n) - 1 / n; low.append(k * k * np.sort(np.linalg.eigvalsh(C @ G @ C))[1] / (4 * k) / J)
        print(f'J={J:2d}, k = 32, 64, 128: k^2 D^2 / J found {" ".join(f"{x:.4f}" for x in row)}, no blend below {" ".join(f"{x:.4f}" for x in low)}', flush=True)
