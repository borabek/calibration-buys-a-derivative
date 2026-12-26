"""Kernels that are not powers. K(z) is the integral of kappa(xi) (1 - cos(xi z)) and kappa behaves like |xi|^-(1+q) for large xi, scores in one dimension.
Family of the lower bound: group i has the law (1 - q_i) omega + q_i (atoms at x_i and 1 - x_i) / 2, the other score is constant.
Loss of the best blend of k out of 2k groups against the best blend of all, by enumeration of all supports. Predicted order k^-(1+q)."""
import itertools
import numpy as np
from math import comb
KERNELS = {'1 - exp(-|z|)': (1, lambda z: 1 - np.exp(-z)), '1 - (1+|z|) exp(-|z|)': (3, lambda z: 1 - (1 + z) * np.exp(-z)), '|z| + z^2 exp(-|z|)/9': (1, lambda z: z + z * z * np.exp(-z) / 9), '1 - exp(-sqrt|z|)': (.5, lambda z: 1 - np.exp(-np.sqrt(z))), '1 - exp(-|z|^1.5)': (1.5, lambda z: 1 - np.exp(-z ** 1.5))}
def family(K, k, c0=.02, t=.25):
    n = 2 * k; x = .48 + .019 * (np.arange(n) + .5) / n; P = np.concatenate([[0, .5, 1], x, 1 - x]); G = K(np.abs(P[:, None] - P[None])); om = np.zeros(len(P)); om[:3] = t, 1 - 2 * t, t
    pi = np.zeros((n, len(P))); pi[np.arange(n), 3 + np.arange(n)] = .5; pi[np.arange(n), 3 + n + np.arange(n)] = .5; D = pi - om; m = np.full(n, c0 / k); b = om + m @ D
    g = -2 * D @ G @ b; assert g.min() > 0, g.min(); q = 2 * c0 * g.mean() / g; assert q.max() <= 1; return m, q, -D @ G @ D.T
def best(m, q, E, keep):
    """min over blends with the given support of the energy of the difference: d'Ed with d = m' - m, sum d/q = 0"""
    n = len(m); off = np.setdiff1d(np.arange(n), keep); d0 = np.zeros(n); d0[off] = -m[off]; A = E[np.ix_(keep, keep)]; r = E[np.ix_(keep, off)] @ d0[off]; a = 1 / q[keep]; s = -(d0[off] / q[off]).sum()
    y = np.linalg.solve(A, np.c_[-r, a]); lam = (s - a @ y[:, 0]) / (a @ y[:, 1]); d0[keep] = y[:, 0] + lam * y[:, 1]; return d0 @ E @ d0      # signs are not imposed, so this is a lower bound for the loss
if __name__ == '__main__':
    for name, (q0, K) in KERNELS.items():
        out = []
        for k in (2, 3, 4, 5, 6, 7):
            m, q, E = family(K, k); ev = np.linalg.eigvalsh(E); assert ev[0] > 0; out.append(min(best(m, q, E, np.array(s)) for s in itertools.combinations(range(2 * k), k)))
        out = np.array(out); ks = np.arange(2, 8); print(f'{name:<24} q = {q0}: loss k=2..7 ' + ' '.join(f'{x:.2e}' for x in out) + ' | loss k^(1+q) ' + ' '.join(f'{x:.2e}' for x in out * ks ** (1 + q0)) + f' | slope of the last three {-np.polyfit(np.log(ks[-3:]), np.log(out[-3:]), 1)[0]:.2f}, predicted {1 + q0}', flush=True)
        if q0 < 2:
            L = []
            for k in (8, 16, 32, 64): m, q, E = family(K, k); L.append(best(m, q, E, np.arange(0, 2 * k, 2)))
            print(' ' * 25 + 'every second group, k = 8, 16, 32, 64: slopes ' + ' '.join(f'{x:.3f}' for x in -np.diff(np.log2(L))), flush=True)
