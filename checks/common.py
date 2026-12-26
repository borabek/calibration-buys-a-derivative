"""Shared helpers: perfectly calibrated score laws at prevalence 1/2 on a uniform grid.
A law is stored as its centred distribution function on N cells, scaled so that dot products are L2[0,1]."""
import numpy as np
from itertools import combinations

def tilt(mass, x):
    """Exponential tilt of a mass vector so that its mean is exactly 1/2 (bisection)."""
    lo, hi = -200.0, 200.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lw = np.log(np.maximum(mass, 1e-300)) + mid * (x - .5); lw -= lw.max()
        q = np.exp(lw); q /= q.sum()
        lo, hi = (mid, hi) if q @ x < .5 else (lo, mid)
    return q
def curve(q):
    """Mass on N+1 grid points -> scaled centred CDF on the N cells."""
    F = np.cumsum(q)[:-1]; N = len(F)
    return (F - F.mean()) / np.sqrt(N)
def random_law(rng, N, rough):
    x = np.linspace(0, 1, N + 1)
    if rough:
        m = np.zeros(N + 1); j = rng.choice(N + 1, size=rng.integers(3, 8), replace=False)
        m[j] = rng.dirichlet(np.ones(len(j))); m[[0, -1]] += .03
    else:   # smooth: logistic-normal scores, as a logistic model would give under covariate shift
        t = np.clip(x, .5 / N, 1 - .5 / N); z = np.log(t / (1 - t)); mu, s = rng.normal(0, .6), rng.uniform(.8, 2.2)
        m = np.exp(-(z - mu) ** 2 / (2 * s * s)) / (t * (1 - t))
    return tilt(m / m.sum(), x)
def face_maxima(Q):
    """best[k-1] = max of w'Qw over simplex faces with at most k groups (stationary points on every face)."""
    n = len(Q); best = []; cur = Q.diagonal().max(); best.append(cur)
    for k in range(2, n + 1):
        S = np.array(list(combinations(range(n), k))); M = np.zeros((len(S), k + 1, k + 1))
        M[:, :k, :k] = Q[S[:, :, None], S[:, None, :]]; M[:, :k, k] = -1; M[:, k, :k] = 1
        ok = np.abs(np.linalg.det(M / np.abs(Q).max() ** .5)) > 1e-300
        r = np.zeros((len(S), k + 1, 1)); r[:, k, 0] = 1
        try: X = np.linalg.solve(M, r)[..., 0]
        except np.linalg.LinAlgError:
            X = np.stack([np.linalg.lstsq(a, b, rcond=None)[0][:, 0] for a, b in zip(M, r)])
        good = X[:, :k].min(1) >= -1e-12
        if good.any(): cur = max(cur, X[good, k].max())
        best.append(cur)
    return np.array(best)
