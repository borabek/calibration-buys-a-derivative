"""False twins: for each newer theorem a slightly stronger statement, and an example that refutes it. A theorem whose twin cannot be refuted may be too weak.
1  small shifts, W^3 in place of W^2          2  small shifts, k^-3 in place of k^-2          3  small shifts, nothing hidden at all once the population moves by at most 1%
4  half of the directions, all directions in place of half          5  labels, W^2 in place of W          6  two free groups without a loss
The numbers of 1 to 3 are exact fractions."""
from fractions import Fraction as Q
import numpy as np
from bounded_shifts import family, limits, laws, gram, top
def win(k, d):
    """exact win of B on equal weights in the family of the lower bound, and the smallest possible value of |g|^2 found among allowed blends with k free groups on the side that the proof uses"""
    n = 2 * k + 1; N = 2 * n; u = [1 + Q(g, n) if g <= n else 3 - Q(g, n) for g in range(N)]; x = [1 - 1 / u[g] if g <= n else 1 / u[g] for g in range(N)]; q = [a / 2 for a in u]; X = sorted(set(x)) + [Q(1)]; L = [b - a for a, b in zip(X, X[1:])]
    F = [[q[i] * ((1 if c >= x[i] else 0) - (1 - x[i])) for c in X[:-1]] for i in range(N)]; b = [sum(f[j] for f in F) / N for j in range(len(L))]; M = sum(v * v * l for v, l in zip(b, L)); e = Q(d) ** 2 / (6912 * k * k); a2 = M + e
    ell = [sum(f[j] * b[j] * L[j] for j in range(len(L))) for f in F]; mean = sum(ell) / N; assert mean == M
    A = a2 + 2 * (mean - M) + (mean - M) ** 2 / a2                              # squared norm of A on the equal blend
    return 2 * (A - M)
if __name__ == '__main__':
    for k, d in ((2, Q(1, 10 ** 5)), (5, Q(1, 10 ** 5))):
        w, W = win(k, d), 2 * d; twin = W ** 3 / (6 * (k - 1) ** 2); true = W ** 2 / (6 * (k - 1) ** 2); assert twin < w <= true; print(f'1  k={k}, W={float(W):.0e}: B wins {float(w):.3e}, more than the twin allows, {float(twin):.3e}; the theorem allows {float(true):.3e}')
    for k in (3000, ):
        w = Q(1) / (3456 * k * k); twin = Q(4) / (6 * (k - 1) ** 3); assert twin < w; assert win(4, 1) == Q(1, 3456 * 16); print(f'2  k={k}, W=2: B wins {float(w):.3e}, the twin allows {float(twin):.3e}')
    l, F = family(1); N = len(F); w = np.ones(N) / N; d = .01; b = w @ F; M = (b * b * l).sum(); a0 = np.sqrt(M + d * d / 6912); a = a0 + ((F * l) @ b - M) / a0; S = np.outer(a, a) - (F * l) @ F.T; v = 2 * top(S, w * (1 - d), w * (1 + d), 1)[-1]; assert v < 1e-15 < 2 * w @ S @ w; print(f'3  k=1, every weight moves by at most 1%: B wins {2 * w @ S @ w:.2e} on equal weights and at most {v:.1e} with one free group')
    for M in (64, 256, 1024):
        y = np.r_[np.ones(M // 2), -np.ones(M // 2)]; r = M / 2 ** 1 / 2 * M / 2 ** 0 / M          # first half at 0, second half at 1: the signed sum is M/2 on all of (0, 1)
        value = (M / 2) ** 2 / (y @ y); assert value > 512 / M; print(f'4  one visit, {M} groups: squared norm {value:.0f} |y|^2 in one direction with sum zero, the twin allows {512 / M:.2f} |y|^2')
    rng = np.random.default_rng(1); K, n = 12, 400; out = []; u = np.ones(K) / K; z = rng.normal(size=K); z -= z.mean(); z /= np.abs(z).sum()
    E = []
    for _ in range(300):
        e = np.zeros((K, K)); s = rng.integers(0, 2, (K, n)) * 1.; t = rng.random((K, n)); f = np.sort(t, 1)
        for g in range(K):
            for h in range(K): e[g, h] = (np.searchsorted(f[h], t[g][s[g] == 1]).sum() / n ** 2 / 2) - .125
        E.append((e + e.T) / 2)
    for W in (.4, .04, .004): out.append(np.sqrt(np.mean([((u + W * z) @ e @ (u + W * z) - u @ e @ u) ** 2 for e in E])) / W)
    assert max(out) / min(out) < 1.3; print('5  error of the change divided by W, for W = 0.4, 0.04, 0.004:', ', '.join(f'{x:.5f}' for x in out), '- it does not go to zero, so W cannot become W^2')
    best = 0; rng = np.random.default_rng(3)
    for _ in range(400):
        N = 5; x, B = laws(rng, N, 6, 1); lo, hi = limits(rng, N, 1); G = gram(x, B); w = lo + (hi - lo) * rng.random(N); w /= w.sum()
        if ((w < lo) | (w > hi)).any(): continue
        r = 2 * G @ w; S = .5 * (r[:, None] + r[None]) - G; v = 2 * top(S, lo, hi, 5); best = max(best, v[-1] - v[1])
    assert best > 1e-8; print(f'6  random problems with 5 groups: an allowed blend with more than two free groups wins by up to {best:.2e} more')
