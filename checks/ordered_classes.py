"""Tests Theorem thm:classes: groups in M lists (classes), with any overlap between the lists.

Part 1 tests the rounding U on [0, m]: increasing, U(0) = 0, U(m) = m, mean x, mean square error at most
1/12 + 1/(4 L^2), at most m + 3 L + 1 jumps. Part 2 draws blends for random classes and compares the mean of the squared
distance with the bound, and the number of groups with k. Part 3 has sweeps over R arcs with far more classes than arcs."""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261226)


def rounding(x, m, L):
    """One random increasing step function at the places x (sorted, in [0, m]); L m is an integer and m >= 2."""
    xi, phi = rng.uniform(-.5, .5), rng.uniform()
    e = lambda y: (xi - (y - 1) + .5) % 1 - .5
    end = e(m - 1)
    V = np.where(x <= 1, x * (1 + xi), np.where(x >= m - 1, m - (m - x) * (1 - end), x + e(x)))
    return np.floor(L * V + phi + 1e-9) / L


# Part 1
for m, L in ((2, 1), (3.5, 2), (7.25, 4), (12.2, 5)):
    x = np.linspace(0, m, 1201); s = np.zeros_like(x); q = s.copy(); T = 40000
    for _ in range(T):
        U = rounding(x, m, L); j = np.diff(U)
        assert j.min() > -1e-9 and abs(U[0]) < 1e-9 and abs(U[-1] - m) < 1e-9 and (j > 1e-9).sum() <= m + 3 * L + 1
        s += U - x; q += (U - x) ** 2
    top = q.max() / T; cap = 1 / 12 + 1 / 4 / L ** 2
    assert np.abs(s / T).max() < 5 * np.sqrt(cap / T) and top < cap * (1 + 5 / np.sqrt(T))
    print(f'rounding m={m} L={L}: largest mean error {np.abs(s / T).max():.4f}, largest mean square {top:.4f}, bound {cap:.4f}', flush=True)


def sample(F, w, cls, n, L, draws):
    """F: groups x places, listed in order inside each class. Returns mean squared distance, bound, largest number of groups."""
    ids = np.unique(cls); W = np.array([w[cls == c].sum() for c in ids])
    D = np.array([(np.abs(np.diff(F[cls == c], axis=0)).sum(0) ** 2).mean() for c in ids])   # squared variation along the list
    a = (2 * W + D / D.sum()) / 3; m = 2 + np.ceil(L * n * a) / L
    Fw = w @ F; tot = 0; most = 0
    for _ in range(draws):
        v = np.zeros(len(w))
        for c, wc, mc in zip(ids, W, m):
            i = np.flatnonzero(cls == c); x = np.concatenate([[0], np.cumsum(w[i]) / wc]) * mc; x[-1] = mc
            v[i] = wc * np.diff(rounding(x, mc, L)) / mc
        assert v.min() > -1e-9 and abs(v.sum() - 1) < 1e-9
        tot += ((v @ F - Fw) ** 2).mean(); most = max(most, (v > 1e-9).sum())
    M = len(ids); assert most <= n + M * (3 * L + 4)
    return tot / draws, (1 + 3 / L ** 2) / 12 * D.sum() / n ** 2, D.sum()


# Part 2: random classes. Along the list every atom moves in one direction, to the right or to the left.
P = 1500; s = (np.arange(P) + .5) / P; worst = 0
for trial in range(24):
    M = rng.integers(1, 5); L = 3; F = []; cls = []
    for c in range(M):
        N = 1200; at = rng.integers(1, 5); p = rng.dirichlet(np.ones(at)); path = np.sort(rng.uniform(size=(at, N)), 1); path = np.where(rng.uniform(size=(at, 1)) < .5, path, path[:, ::-1])
        lo = rng.uniform(0, .7, at); path = lo[:, None] + (rng.uniform(.05, 1, at) * (1 - lo))[:, None] * path
        F.append(sum(p[j] * (path[j][:, None] <= s) for j in range(at))); cls += [c] * N
    F = np.vstack(F); cls = np.array(cls); w = rng.gamma(1, size=len(cls)); w /= w.sum()
    got, cap, _ = sample(F, w, cls, int(rng.integers(20, 120)), L, 60); worst = max(worst, got / cap); assert got <= cap * 1.1
print(f'24 random families: mean squared distance over bound at most {worst:.3f}', flush=True)

# Part 3: R arcs, 40 classes of sweeps with random masses on the arcs, reduced to at most R classes with the same mixture.
for R in (2, 3, 5):
    C, N = 40, 1500; p = rng.dirichlet(np.full(R, .3), C); w0 = rng.dirichlet(np.ones(C))
    r = linprog(rng.normal(size=C), A_eq=p.T, b_eq=w0 @ p, bounds=(0, None), method='highs-ds'); keep = np.flatnonzero(r.x > 1e-12)
    assert len(keep) <= R and np.abs(r.x @ p - w0 @ p).max() < 1e-9
    t = (np.arange(N) + .5) / N; arc = np.minimum((s * R).astype(int), R - 1); u = s * R - arc
    F = np.vstack([np.where(t[:, None] <= u, np.cumsum(p[c])[arc], np.cumsum(p[c])[arc] - p[c][arc]) for c in keep])
    cls = np.repeat(np.arange(len(keep)), N); w = np.repeat(r.x[keep], N) / N; n = 150
    got, cap, span = sample(F, w, cls, n, 6, 120); assert span <= 1 + 1e-2 and got <= cap * 1.1
    print(f'R={R}: {C} classes reduced to {len(keep)}, spans add up to {span:.3f}, 12 n^2 times mean squared distance {12 * n * n * got:.3f}, bound {12 * n * n * cap:.3f}')
print('no violation')
