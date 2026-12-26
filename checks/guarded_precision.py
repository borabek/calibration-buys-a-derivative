"""Average precision with missing people inside the certificate (Lean: precision_guarded), on random and on searched populations. In 4000 populations the difference with any added people
must stay below the difference with the two extra groups of people plus 2 e / (1 + e). The old allowance 2 e + spill(e) + spill(h) is shown for comparison. Then the extra members
in the households that study/guarded_certificate.py writes are compared with a slow direct construction."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
import numpy as np, scipy.sparse as sp
import guarded_certificate as gc
spill = lambda x: x * np.log1p(1 / x)
def ap(P, N): U, V = np.cumsum(P), np.cumsum(N); return (P * np.divide(U, U + V, out=np.zeros_like(U), where=U + V > 0)).sum() / U[-1]
gap = lambda T: ap(T[0].sum(0), T[1].sum(0)) - ap(T[0].sum(1), T[1].sum(1))                 # axis 1 the value of A, axis 2 of B, from the highest score down
if __name__ == '__main__':
    t0 = time.time(); rng = np.random.default_rng(22); Q = 8; least, ratio = 9., []
    for _ in range(4000):
        T = np.zeros((2, Q + 1, Q + 1)); T[:, :Q, :Q] = rng.dirichlet(np.full(2 * Q * Q, rng.choice([.05, .3, 1.]))).reshape(2, Q, Q) + 1e-12; e = np.exp(rng.uniform(np.log(1e-3), 0)); p, n = T.sum((1, 2)); G = T.copy(); G[0][Q, 0] += e * p; G[1][0, Q] += e * n; top = gap(G) + 2 * e / (1 + e); best = gap(T)
        for k in range(14):
            X = T.copy(); u, v = (rng.random(2) if k % 3 else (1, 1)); i, j = rng.integers(Q, size=2), rng.integers(Q, size=2); worst = rng.random() < .4; X[0][(Q - 1, 0) if worst else tuple(i)] += u * e * p; X[1][(0, Q - 1) if worst else tuple(j)] += v * e * n; best = max(best, gap(X))
        least = min(least, top - best); ratio.append((top - gap(T)) / (2 * e + spill(e) + spill(e * n / p)))
    print(f'missing people inside, 4000 populations: least distance to the bound {least:.1e}; allowance against the old one: median {np.median(ratio):.2f}, largest {max(ratio):.2f}'); assert least >= -1e-12
    R0 = gc.R0; X = sp.csr_matrix(rng.integers(0, 5, (300, 2 * R0)) * (rng.random((300, 2 * R0)) < .01) * 37.); X[0, 5] = 111.; e = F(3, 200); Y, size = gc.guard(X.tocsr(), e); D = X.toarray(); used = np.argwhere(D); A = max((z % R0) // 12 for _, z in used) + 1; B = max(z % R0 % 12 for _, z in used) + 1; Z = np.zeros((300, 2 * gc.R))
    for h, z in used: a, b, o = z % R0 // 12 + 1, z % R0 % 12 + 1, z // R0; Z[h, a * 13 + b + gc.R * o] += 200 * D[h, z]; Z[h, (gc.R + A * 13) if o else B] += 3 * D[h, z]
    assert (Y.toarray() == Z).all() and np.allclose(size, D.sum(1) * 203); print(f'extra members of 300 households equal to the direct construction; {time.time() - t0:.0f}s')
