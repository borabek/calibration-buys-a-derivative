"""Limit of the best win in the random model when m / log n -> lam. W_k(lam) is the maximum of v'(A - B)v over blends v of k groups and Gram matrices with, for every set T of groups,
tr(A_T / r) - log det(A_T / r) + tr B_T - log det B_T - 2|T| <= 2|T| / lam.
Computed by a local solver from several starts, so every printed W_k is a lower bound of the true W_k up to 1e-6. k = 1 is compared with its closed form.
Part 2: random models of growing size. Best single group and best pair, exact. For the best single group also the level that one of n groups passes on average, for n up to e^10000."""
import itertools, sys
from multiprocessing import Pool
import numpy as np
from scipy.optimize import brentq, minimize
from scipy.special import gammaln, logsumexp
def single(r, c):
    """max r a - b with a - 1 - log a + b - 1 - log b <= c"""
    ab = lambda mu: (mu / (mu - r), mu / (mu + 1)); mu = brentq(lambda mu: sum(x - 1 - np.log(x) for x in ab(mu)) - c, r * (1 + 1e-12), 1e9); a, b = ab(mu); return r * a - b
def W(a, K=8, starts=14):
    """values and weights for k = 1..K; every start uses the best point for k - 1, extended by a group with the identity block"""
    r, lam = a; rng = np.random.default_rng(1); out, old = [], None
    for k in range(1, K + 1):
        il = np.tril_indices(k); n = len(il[0]); by = [np.array(list(itertools.combinations(range(k), j))) for j in range(1, k + 1)]; size = np.concatenate([np.full(len(T), j + 1) for j, T in enumerate(by)]); E = np.eye(k)[il]
        def factors(x): L, M = np.zeros((k, k)), np.zeros((k, k)); L[il] = x[:n]; M[il] = x[n:2 * n]; return L, M
        def win(x):
            L, M = factors(x); s = (x[2 * n:] ** 2).sum(); v = x[2 * n:] ** 2 / s; p, q = L.T @ v, M.T @ v; g = 2 * lam * (r * L @ p - M @ q); return -lam * (r * p @ p - q @ q), -np.r_[(2 * lam * r * np.outer(v, p))[il], (-2 * lam * np.outer(v, q))[il], 2 * x[2 * n:] / s * (g - g @ v)]
        def room(x):
            t = 2 * size / lam
            for F in factors(x): G = F @ F.T; t = t - np.concatenate([np.trace(H := G[T[:, :, None], T[:, None, :]], axis1=1, axis2=2) - np.linalg.slogdet(H)[1] - T.shape[1] for T in by])
            return t
        def slope(x):
            cols = []
            for F in factors(x):
                G = F @ F.T; rows = []
                for T in by: D = np.zeros((len(T), k, k)); D[np.arange(len(T))[:, None, None], T[:, :, None], T[:, None, :]] = np.eye(T.shape[1]) - np.linalg.inv(G[T[:, :, None], T[:, None, :]]); rows.append((-2 * D @ F)[:, il[0], il[1]])
                cols.append(np.concatenate(rows))
            return np.c_[cols[0], cols[1], np.zeros((len(size), k))]
        begin = [np.r_[E + c * rng.normal(size=n) + .08, E + c * rng.normal(size=n) - .04, 1.5, .4 + .5 * rng.random(k - 1)] for c in np.linspace(.05, .3, starts)] + [np.r_[E + .15 * rng.normal(size=n) + .1, E + .15 * rng.normal(size=n) - .05, .5 + rng.random(k) * (s % 3)] for s in range(starts)]
        if old is not None:
            for e in (.1, .2, .3, .4, max(.05, old[2].min())): L, M = np.eye(k), np.eye(k); L[:-1, :-1], M[:-1, :-1] = old[0], old[1]; L[-1, :-1] = .1; M[-1, :-1] = -.05; begin.append(np.r_[L[il], M[il], old[2], e])
        best = (-9, None)
        for x in begin:
            try: o = minimize(win, x, jac=True, constraints=dict(type='ineq', fun=room, jac=slope), method='SLSQP', options=dict(maxiter=500, ftol=1e-10))
            except np.linalg.LinAlgError: continue
            if np.isfinite(o.fun) and room(o.x).min() > -1e-6 and -o.fun > best[0]: u = o.x[2 * n:]; best = (-o.fun, (*factors(o.x), np.abs(u) / np.sqrt((u ** 2).sum())))
        old = best[1]; out.append((best[0], np.sort(old[2] ** 2)[::-1]))
    return out
def tail(r, lam, logn):
    """lam times the level x with P(r chi^2_m / m - chi'^2_m / m > x) = 1/n, m = lam log n, by integration on a grid: the typical best single win among n groups"""
    m = lam * logn; f = lambda y, s: (m / 2 - 1) * np.log(y / s) - m * y / (2 * s) + m / 2 * np.log(m / 2) - gammaln(m / 2) - np.log(s); b = np.linspace(1e-6, 6, 1500); a = np.linspace(1e-6, 40 * r / min(1, lam) + 6, 60001); da = a[1]
    T = np.logaddexp.accumulate(f(a, r)[::-1])[::-1] + np.log(da); P = lambda x: logsumexp(np.interp(b + x, a, T, right=-1e9) + f(b, 1.)) + np.log(b[1] - b[0]); return lam * brentq(lambda x: P(x) + logn, r - 1 + 1e-3, 30 / min(1, lam) * r)
def model(a):
    n, m, r, seed = a; rng = np.random.default_rng(seed); A = rng.normal(size=(n, m)) * np.sqrt(r / m); B = rng.normal(size=(n, m)) / np.sqrt(m); d = (A * A).sum(1) - (B * B).sum(1); top = d.max()
    for i in range(0, n, 500):
        q = d[i:i + 500, None] + d[None] - 2 * (A[i:i + 500] @ A.T - B[i:i + 500] @ B.T); g = d[i:i + 500, None] - d[None]
        with np.errstate(all='ignore'): t = np.where(q < 0, np.clip(.5 - g / (2 * q), 0, 1), 0)
        top = max(top, (d[None] + t * (g - q) + t * t * q).max())
    return d.max(), top
if __name__ == '__main__':
    J = [(r, lam) for r in (.25, .5) for lam in (.5, 1, 1.5, 2, 3, 4, 8)]
    with Pool(5) as pool:
        R = dict(zip(J, pool.map(W, J, chunksize=1)))
        for (r, lam), v in R.items():
            w = np.array([x[0] for x in v]); assert abs(w[0] - lam * single(r, 2 / lam)) < 1e-4 and np.all(np.diff(w) > -1e-6)
            print(f'r={r} lam={lam}: lam W_k, k=1..8: ' + ' '.join(f'{x:.3f}' for x in w) + f' | pair / eight {w[1] / w[7]:.3f} | weights for k=4 {np.round(v[3][1], 2)}', flush=True)
        for r, lam in ((.25, 1), (.25, 2), (.5, 2)): print(f'r={r} lam={lam}: lam times the typical best single win for log n = 10, 100, 1000, 10000: ' + ' '.join(f'{tail(r, lam, l):.3f}' for l in (10, 100, 1000, 10000)) + f', limit {lam * single(r, 2 / lam):.3f}', flush=True)
        for r, lam in ((.25, 1), (.25, 2), (.5, 2)):
            for n in (100, 1000, 8000):
                m = max(1, round(lam * np.log(n))); x = np.array(pool.map(model, [(n, m, r, s) for s in range(8 if n > 5000 else 20)])); l = m / np.log(n); print(f'random model r={r} n={n} m={m}: lam times best single {l * np.median(x[:, 0]):.3f} (limit {lam * single(r, 2 / lam):.3f}), best pair {l * np.median(x[:, 1]):.3f} (limit {R[r, lam][1][0]:.3f})', flush=True)
