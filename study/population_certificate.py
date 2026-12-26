"""Certificates for populations: naive Bayes against gradient boosting on the 2019 survey, one adult per household.
Not registered. Models and cut points come from 2018 data. Usage: population_certificate.py"""
import sys, time
from fractions import Fraction as F
import numpy as np, pandas as pd
from exact_certificate import multipliers, wins
REGIONS = ['9 23 25 33 44 50 34 36 42', '17 18 26 39 55 19 20 27 29 31 38 46', '10 11 12 13 24 37 45 51 54 1 21 28 47 5 22 40 48', '4 8 16 30 32 35 49 56 2 6 15 41 53']
DIVISIONS = ['9 23 25 33 44 50', '34 36 42', '17 18 26 39 55', '19 20 27 29 31 38 46', '10 11 12 13 24 37 45 51 54', '1 21 28 47', '5 22 40 48', '4 8 16 30 32 35 49 56', '2 6 15 41 53']
index = lambda rows: {int(s): k for k, r in enumerate(rows) for s in r.split()}

def matrices(TA, TB):
    """symmetric sums of the pair averages: P + P' and U + U', in fractions"""
    n = [int(v) for v in (TA[0] + TA[1]).sum(1)]; K = len(n); p, m = TA[0].sum(1), TA[1].sum(1); u2 = wins(*TB) - wins(*TA); c = lambda i, j: n[i] * n[j] - (n[i] if i == j else 0)
    P = [[F(int(p[i]) * int(m[j]) + int(p[j]) * int(m[i]), c(i, j)) for j in range(K)] for i in range(K)]
    return n, P, [[F(int(u2[i, j] + u2[j, i]), 2 * c(i, j)) for j in range(K)] for i in range(K)]
def noise(n, i, j): return F(4, n[i]) + F(4, n[j]) + (F(8, n[i]) if i == j else 0)
def radii(n, l): return np.array([[(float(noise(n, i, j)) * float(l) / 2) ** .5 for j in range(len(n))] for i in range(len(n))])
fl = lambda M: np.array([[float(v) for v in r] for r in M])

def smallest(TA, TB, l, steps=14):
    """smallest t for which a certificate seems to exist, in floating point"""
    n, P, U = matrices(TA, TB); P, U, E = fl(P), fl(U), radii(n, l) if l else 0; lo, hi = -1., 1.
    for _ in range(steps):
        t = (lo + hi) / 2; z = t * P - U - E; lo, hi = (lo, t) if multipliers(-z / np.abs(z).max())[1] <= 1e-6 else (t, hi)
    return hi

def certificate(TA, TB, l, t):
    """(n, L, N, d) in fractions with t(P+P') - (U+U') = L d L' + N and 2 N^2 >= noise * l, or None"""
    n, P, U = matrices(TA, TB); K = len(n); Q = [[t * P[i][j] - U[i][j] for j in range(K)] for i in range(K)]; z = fl(Q) - radii(n, l); c = np.abs(z).max(); M, s = multipliers(-z / c)
    if s > 0: return None
    e, V = np.linalg.eigh(z / c - M + s / 2); G = ((V * np.maximum(e, 0)) @ V.T + 1e-9 * np.eye(K)) * c
    A = [[F(round(float(G[max(i, j), min(i, j)]) * 2**44), 2**44) for j in range(K)] for i in range(K)]; N = [[Q[i][j] - A[i][j] for j in range(K)] for i in range(K)]
    if any(N[i][j] < 0 or 2 * N[i][j]**2 < noise(n, i, j) * l for i in range(K) for j in range(K)): return None
    L = [[F(0)] * K for _ in range(K)]; d = [F(0)] * K
    for r in range(K):
        d[r] = A[r][r]
        if d[r] <= 0: return None
        for i in range(r, K): L[i][r] = A[i][r] / d[r]
        for i in range(r + 1, K):
            for j in range(r + 1, K): A[i][j] -= L[i][r] * d[r] * L[j][r]
    return n, L, N, d

def write(path, TA, TB, l, t, cert):
    n, L, N, d = cert; K, q = TA[0].shape; rows = [f'{K} {q} {l} {t}', ' '.join(map(str, n))] + [' '.join(map(str, r)) for T in (*TA, *TB) for r in T] + [' '.join(map(str, r)) for M in (L, N, [d]) for r in M]
    open(path, 'w').write('\n'.join(rows) + '\n')

if __name__ == '__main__':
    t0 = time.time(); old = np.load('data/scores_50000.npz'); new = np.load('data/s2_2019_50000.npz'); st = new['state']; q = 12
    H = pd.read_pickle('data/households_2019.pkl'); assert (H.ST.to_numpy() == st).all()
    order = np.random.default_rng(0).permutation(len(st)); keep = order[np.unique(H.hh.to_numpy()[order], return_index=True)[1]]; y = new['y'][keep].astype(int); print(f'{len(st)} adults, {len(keep)} households')
    def level(m): return np.searchsorted(np.unique(np.quantile(old[m][old['part'] == 2], np.linspace(0, 1, q + 1)[1:-1])), new[m][keep], side='right')
    la, lb = level('boosting|global'), level('naive-bayes|global')
    for name, idx, l, t in (('regions', index(REGIONS), F(6), F(-9, 200)), ('divisions', index(DIVISIONS), F(15, 2), F(1, 200)), ('states', {int(s): i for i, s in enumerate(np.unique(st))}, F(11), None)):
        K = max(idx.values()) + 1; g = np.array([idx[int(s)] for s in st[keep]])
        def table(v): T = np.zeros((2, K, q), int); np.add.at(T, (1 - y, g, v), 1); return T[0], T[1]
        TA, TB = table(la), table(lb); n = (TA[0] + TA[1]).sum(1); print(f'{name}: {K} groups of {n.min()} to {n.max()}; smallest bound for the sample {smallest(TA, TB, 0):.4f}, for the population {smallest(TA, TB, l):.4f}')
        if t is not None: c = certificate(TA, TB, l, t); assert c, 'no certificate'; write(f'results/population_{name}.txt', TA, TB, l, t, c); print(f'  certificate for t = {t} = {float(t)} written')
    print(f'{time.time() - t0:.0f}s')
