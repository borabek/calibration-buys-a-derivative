"""Constants for the calibrated AUROC at prevalence 1/2: 1/12 <= k^2 S_k <= 1/3 in the limit, 2/(27((k+1)^2+3/2)) for every k.
Everything from pairwise AUROC of atomic laws; sparse blends optimised over positions and weights."""
import numpy as np
from multiprocessing import Pool
from scipy.optimize import minimize
w1 = lambda x: 4 / 3 * np.maximum(x, 1 - x); w2 = lambda x: 1 / (2 * np.maximum(x, 1 - x)**2)
def ell1(x): return np.minimum(x, 1 - x) / 6
def ell2(x): M = np.maximum(x, 1 - x); return (1 - M) * (4 * M - 1) / (16 * M * M)
FAM = {'uniform': (w1, ell1, 1 / 3, 1 / 27), 'optimised': (w2, ell2, 12**-.5, 7 / 96)}
def delta(x, v, name):
    """AUROC(B) - AUROC(A) = 1/2 + E|S-S'| at prevalence 1/2, atoms at 0, x, 1 for B and 0, 1/2, 1 for A"""
    w, ell, a0, N = FAM[name]; q = 1 / (2 * np.maximum(x, 1 - x)); a = a0 + (ell(x) - N) / a0; assert a.min() > 0 and a.max() < .5
    hi = v @ (.5 - q * x); lo = v @ (1 - q) - hi; m = v * q; B = 2 * (lo * hi + lo * m @ x + hi * m @ (1 - x)) + m @ np.abs(x[:, None] - x[None]) @ m; aw = v @ a; A = 2 * (2 * (.5 - aw) * 2 * aw * .5 + (.5 - aw)**2); return B - A
def run(job):
    name, k = job; rng = np.random.default_rng(k); w, ell, a0, N = FAM[name]; n = 1500; x = (np.arange(n) + .5) / n; dense = delta(x, w(x) / w(x).sum(), name); best = -np.inf
    def f(z): v = np.exp(z[k:] - z[k:].max()); return -delta(1 / (1 + np.exp(-z[:k])), v / v.sum(), name)
    for s in range(12):
        c = np.clip((np.arange(k) + .5) / k + rng.normal(0, .15 / k, k), .01, .99); r = minimize(f, np.r_[np.log(c / (1 - c)), rng.normal(0, .2, k)], method='L-BFGS-B', options=dict(maxiter=400)); best = max(best, -r.fun)
    return name, k, dense, dense - best
if __name__ == '__main__':
    with Pool(5) as p: R = p.map(run, [(n, k) for n in FAM for k in (1, 2, 4, 8, 12, 16)], chunksize=1)
    for name in FAM: print(name, 'dense', f"{[r for r in R if r[0] == name][0][2]:.6f}", 'sup', f'{2 * (FAM[name][2]**2 - FAM[name][3]):.6f}', ' k^2 gap', ' '.join(f'{k}:{k * k * g:.4f}' for n, k, _, g in R if n == name))
    print('proved bound for every k holds:', all(g >= 2 / (27 * ((k + 1)**2 + 1.5)) - 1e-6 for n, k, _, g in R if n == 'uniform'))
