"""Average precision: a reversal of order 1/k^2 that no blend of k groups shows.

One pair of score values is shared by all groups, one pair belongs to each group. Model A spreads
the group pairs more, model B spreads the shared pair more. Exact piecewise integration."""
import numpy as np

rng = np.random.default_rng(7)

def j_gap(k, w):
    """2(J_B - J_A), J = outcome rate times average precision, ties broken at random."""
    K = 256 * k; a = 1 / (32 * K); s = a / (64 * k)
    c = np.concatenate([[.75], .5 - (8 * np.arange(K) + 4) * a])
    m = np.concatenate([[.25], w / 4])
    dA = np.concatenate([[s], np.full(K, 2 * a)]); dB = np.concatenate([[2 * s], np.full(K, a)])
    b = np.repeat(m, 2); sg = np.tile([1., -1.], K + 1)
    cum = np.concatenate([[0.], np.cumsum(b)])
    x, d = np.repeat(c, 2) + sg * np.repeat(dA, 2), sg * np.repeat(dB - dA, 2)
    assert (np.diff(x) < 0).all() and (np.diff(x + d) < 0).all() and x.min() > .25 - 1e-12
    # curves: gA linear pieces, difference D linear pieces; integrate D (2 gA + D) / u^2
    gA = np.concatenate([[0.], np.cumsum(x * b)]); D = np.concatenate([[0.], np.cumsum(d * b)])
    tot = 0.
    for t in np.flatnonzero(b > 0):
        lo, hi = cum[t], cum[t + 1]
        nodes, wt = np.polynomial.legendre.leggauss(24)
        u = lo + (hi - lo) * (nodes + 1) / 2
        g = gA[t] + x[t] * (u - lo); e = D[t] + d[t] * (u - lo)
        tot += (hi - lo) / 2 * np.sum(wt * e * (2 * g + e) / u**2)
    return tot, a, s

for k in (1, 2, 4, 8):
    K = 256 * k
    full, a, s = j_gap(k, np.full(K, 1 / K))
    worst = -np.inf
    for trial in range(200):
        S = rng.choice(K, k, replace=False) if trial else np.arange(k)
        w = np.zeros(K); w[S] = 1 / k if trial % 2 == 0 else rng.dirichlet(np.ones(k))
        worst = max(worst, j_gap(k, w)[0])
    print(f"k={k}: k-group blends {worst * k * k:+.3e}/k^2 (proved <= {-a / (64 * k) * k * k:+.3e}), "
          f"all groups {full * k * k:+.3e}/k^2 (proved >= {a / (1024 * k) * k * k:+.3e})")
    assert worst <= -a / (64 * k) and full >= a / (1024 * k)
print("all checks passed")
