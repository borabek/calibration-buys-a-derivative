"""Turn a conic bound into a certificate in exact fractions, for lean/Check.lean (exploratory).
All matrices are integers built from counts, so the verdict is about the sample itself, with no rounding."""
import sys
from fractions import Fraction as F
import numpy as np

def multipliers(M, iters=6000):
    """ADMM of blend_audit.conic, returning N, s"""
    K = len(M); E = np.ones((K, K)); X = E / K**2; N = np.zeros((K, K)); S = N.copy(); sig = 1.
    for it in range(1, iters + 1):
        s = ((M + S + N).sum() + (X.sum() - 1) / sig) / K**2; l, V = np.linalg.eigh(s * E - M - N - X / sig); S = (V * np.maximum(l, 0)) @ V.T
        Nn = np.maximum(s * E - M - S - X / sig, 0); dual = np.abs(Nn - N).max() * sig; N = Nn; R = M + S + N - s * E; X = X + sig * R
        if it % 25 == 0: p = np.abs(R).max(); sig *= 1.5 if p > 3 * dual else (1 / 1.5 if dual > 3 * p else 1)
    return N, s

def wins(pos, neg):
    return pos @ (np.cumsum(neg, 1) * 2 - neg).T          # twice the ranked pairs, integers
def certificate(TA, TB, t):
    """TA, TB = (pos, neg) integer tables; returns (L, N, d) in fractions with t(P+P') - (U+U') = L d L' + N, or None"""
    P = np.outer(TA[0].sum(1), TA[1].sum(1)); U2 = wins(*TB) - wins(*TA); K = len(P); n = (TA[0] + TA[1]).sum(1).astype(float)
    Q = [[t * int(P[i, j] + P[j, i]) - F(int(U2[i, j] + U2[j, i]), 2) for j in range(K)] for i in range(K)]
    z = np.array([[float(v) for v in r] for r in Q]) / np.outer(n, n); c = np.abs(z).max(); N, s = multipliers(-z / c)   # want z = S + N
    G = z / c - N; e = np.linalg.eigvalsh(G)[0]; 
    N = np.maximum(N - max(0, 1e-9 - e) * np.eye(K), 0) if e < 1e-9 else N
    Z = 2**44; Nq = [[F(int(max(0, np.floor(N[min(i, j), max(i, j)] * c * n[i] * n[j] * 1024))), 1024) for j in range(K)] for i in range(K)]
    A = [[Q[i][j] - Nq[i][j] for j in range(K)] for i in range(K)]; L = [[F(0)] * K for _ in range(K)]; d = [F(0)] * K
    for r in range(K):
        d[r] = A[r][r]
        if d[r] <= 0: return None
        for i in range(r, K): L[i][r] = A[i][r] / d[r]
        for i in range(r + 1, K):
            for j in range(r + 1, K): A[i][j] -= L[i][r] * d[r] * L[j][r]
    return L, Nq, d

def write(path, TA, TB, t, cert):
    L, N, d = cert; K, q = TA[0].shape; rows = [f'{K} {q} {t}']
    for T in (*TA, *TB): rows += [' '.join(map(str, r)) for r in T]
    for M in (L, N, [d]): rows += [' '.join(map(str, r)) for r in M]
    open(path, 'w').write('\n'.join(rows) + '\n')

if __name__ == '__main__':
    a, b, levels, t = sys.argv[1], sys.argv[2], int(sys.argv[3]), F(sys.argv[4]); d = np.load('data/scores_50000.npz'); k = d['part'] == 3
    y = d['y'][k].astype(int); g = np.unique(d['state'][k], return_inverse=True)[1]; K = g.max() + 1
    def table(s):
        l = np.searchsorted(np.unique(np.quantile(s, np.linspace(0, 1, levels + 1)[1:-1])), s, side='right'); T = np.zeros((2, K, levels), int); np.add.at(T, (1 - y, g, l), 1); return T[0], T[1]
    TA, TB = table(d[f'{a}|global'][k]), table(d[f'{b}|global'][k]); c = certificate(TA, TB, t)
    if c is None: sys.exit('no certificate at this bound')
    write(sys.argv[5], TA, TB, t, c); print('certificate written')
