"""Bounded shifts: every group has a weight between two limits. All outcome rates are 1/2. The win of B is 2 (|a_v|^2 - |b_v|^2), exact for scores with finitely many values.
Part 1: random problems and random limits. The largest win on all allowed blends against the largest on those with at most k groups strictly between their limits; both exact, over all faces of the box.
Claims tested: loss <= 1 / (3 (k - 1)^2) and loss <= W^2 / (6 (k - 1)^2), where W is the sum of the lengths of the ranges.
Part 2: the family for the lower bound. A never loses on an allowed blend with at most k groups between limits (1 -+ d) / N, but B wins by d^2 / (3456 k^2) on equal weights."""
import itertools, time
import numpy as np
def faces(N, k):
    """blocks (free groups, choices of limits for the others) for every set of k free groups"""
    H = np.array(list(itertools.product((0, 1), repeat=N - k)), dtype=float).reshape(2 ** (N - k), N - k)
    for f in itertools.combinations(range(N), k): yield np.array(f, int), np.array([i for i in range(N) if i not in f], int), H
def top(Q, lo, hi, kmax):
    """largest v'Qv on the box with sum 1, for at most j free groups, j = 1..kmax: stationary points inside every face"""
    N = len(lo); best = -np.inf; out = []
    for k in range(1, kmax + 1):
        for f, r, H in faces(N, k):
            V = np.zeros((len(H), N)); V[:, r] = lo[r] + H * (hi - lo)[r]; m = 1 - V.sum(1)
            if k == 1: V[:, f[0]] = m
            else:
                K = np.zeros((k + 1, k + 1)); K[:k, :k] = 2 * Q[np.ix_(f, f)]; K[:k, k] = K[k, :k] = 1; R = np.c_[-2 * V @ Q[:, f], m]
                V[:, f] = np.linalg.lstsq(K, R.T, rcond=None)[0][:k].T; V[:, f] += ((m - V[:, f].sum(1)) / k)[:, None]
            ok = ((V >= lo - 1e-12) & (V <= hi + 1e-12)).all(1)
            if ok.any(): best = max(best, np.einsum('ij,jk,ik->i', V[ok], Q, V[ok]).max())
        out.append(best)
    return np.array(out)
def laws(rng, N, L, kind):
    """N laws with mean 1/2 on a common grid"""
    x = np.sort(np.r_[0, rng.random(L), 1]); B = np.zeros((N, L + 2))
    for g in range(N):
        if kind == 0: b = rng.dirichlet(np.ones(L) * .3) * rng.random()
        else: b = np.zeros(L); b[rng.integers(L)] = 1
        s = b @ x[1:-1]; c = min(1, .5 / max(s, 1e-9), .5 / max(b.sum() - s, 1e-9)); b = b * c * (rng.random() ** .2); s = b @ x[1:-1]; B[g] = np.r_[.5 - b.sum() + s, b, .5 - s]
    return x, B
def gram(x, B): F = np.cumsum(B, 1)[:, :-1] - .5; return (F * np.diff(x)) @ F.T
def limits(rng, N, kind):
    w = rng.dirichlet(np.ones(N) * 3) if kind % 2 else np.ones(N) / N
    if kind < 2: d = rng.random() * .9; return w * (1 - d), w * (1 + d)
    lo = w * rng.random(N); return lo, w + (1 - w) * rng.random(N) ** 3 * .5
def family(k):
    n = 2 * k + 1; g = np.arange(2 * n); u = np.where(g <= n, 1 + g / n, 3 - g / n); x = np.where(g <= n, 1 - 1 / u, 1 / u); q = u / 2; N = 2 * n; X = np.r_[x, 1]; F = np.zeros((N, N))
    for i in range(N): F[i] = q[i] * ((X[:-1] >= x[i] - 1e-12) - (1 - x[i]))
    return np.diff(X), F
if __name__ == '__main__':
    t0 = time.time(); rng = np.random.default_rng(5); worst = np.zeros((2, 2)); count = 0; positive = 0
    while time.time() - t0 < 25:
        N = int(rng.integers(5, 8)); kind = int(rng.integers(2)); x, B = laws(rng, N, int(rng.integers(3, 9)), kind); lo, hi = limits(rng, N, int(rng.integers(4)))
        if kind and rng.random() < .7: QA = np.zeros((N, N))                       # A constant in every group: the win is minus the square of B, and the target is an inner blend
        else: QA = gram(*laws(rng, N, 5, 0))
        QB = gram(x, B)
        if rng.random() < .6:                                                      # tilt the linear part so that a chosen inner blend is stationary
            w = lo + (hi - lo) * rng.random(N); w /= w.sum(); r = 2 * (QB - QA) @ w; QA = QA + .5 * (r[:, None] + r[None])
        v = 2 * top(QA - QB, lo, hi, N); W = (hi - lo).sum(); count += 1
        for i, k in enumerate((2, 3)):
            loss = v[-1] - v[k - 1]; positive += loss > 1e-9; worst[i] = np.maximum(worst[i], [loss * 3 * (k - 1) ** 2, loss * 6 * (k - 1) ** 2 / W ** 2])
    print(f'{count} random problems, {positive} of {2 * count} losses positive. Largest loss as a share of the bound 1/(3(k-1)^2) and of W^2/(6(k-1)^2): k=2: {worst[0, 0]:.4f}, {worst[0, 1]:.4f}; k=3: {worst[1, 0]:.4f}, {worst[1, 1]:.4f}', flush=True); assert worst.max() <= 1 + 1e-9
    for k in (1, 2):
        for d in (1., .5, .1):
            l, F = family(k); N = len(F); w = np.ones(N) / N; b = w @ F; M = (b * b * l).sum(); a0 = np.sqrt(M + d * d / (6912 * k * k)); a = a0 + ((F * l) @ b - M) / a0; assert a.min() >= 0 and a.max() <= .5
            Q = np.outer(a, a) - (F * l) @ F.T; v = 2 * top(Q, w * (1 - d), w * (1 + d), k)[-1]; win = 2 * w @ Q @ w
            print(f'k={k}, {N} groups, limits (1 -+ {d})/{N}: win of B on equal weights {win:.2e}, predicted {d * d / (3456 * k * k):.2e}; its largest win with at most {k} groups between limits {v:.2e}', flush=True); assert abs(win * 3456 * k * k / d ** 2 - 1) < 1e-6 and v <= 1e-15
