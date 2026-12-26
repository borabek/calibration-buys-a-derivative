"""The best single group. Write the win as |a_v|^2 - |b_v|^2 and let g be the group with the largest |a_g|. Then no blend wins by more than |b_g|^2 above group g.
If a_g and b_g are independent between and across groups, the mean of |b_g|^2 is that of a fixed group, whatever the law of the a_g is.
Part 1: the random model, loss of the best single group and of the best pair as a share of the best blend found, and the ratio |b_g|^2 / |a_g|^2 that bounds the first.
Part 2: the same model with the a_g and b_g of a group correlated.
Part 3: the comparisons of 51 states in 2018, where the split into convex and concave part comes from the eigenvalues of the matrix of the win."""
import json, sys
import numpy as np
sys.path[:0] = ['study', 'checks']
from blend_audit import ascend, pairs, pencil
def top_blend(K, starts=12):
    d = np.diag(K); n = len(K); W = [np.full(n, 1 / n)] + [.9 * np.eye(n)[g] + .1 / n for g in np.argsort(-d)[:starts]]; return max(w @ K @ w for w in (ascend(K, w, 3000) for w in W))
def best_pair(K):
    d = np.diag(K); q = d[:, None] + d[None] - 2 * K; u = K - d[None]
    with np.errstate(all='ignore'): t = np.where(q < 0, np.clip(-u / q, 0, 1), 0)
    return max((d[None] + 2 * t * u + t * t * q).max(), d.max())
if __name__ == '__main__':
    rng = np.random.default_rng(0)
    for rho in (0, .8):
        print('independent' if rho == 0 else f'correlation {rho} between a and b, split by eigenvalues', flush=True)
        for m, r in ((2, .5), (2, 2.), (5, .5), (20, .5)):
            row = []
            for n in (50, 500, 3000):
                x = []
                for _ in range(20):
                    z = rng.normal(size=(n, m)); a = z * np.sqrt(r / m); b = (rho * z + np.sqrt(1 - rho ** 2) * rng.normal(size=(n, m))) / np.sqrt(m); K = a @ a.T - b @ b.T
                    if rho: ev, V = np.linalg.eigh(np.array([[r / m - rho ** 2 / m, -rho * np.sqrt(1 - rho ** 2) / m], [-rho * np.sqrt(1 - rho ** 2) / m, -(1 - rho ** 2) / m]])); e = (b * np.sqrt(m) - rho * z) / np.sqrt(1 - rho ** 2); A, B = [np.sqrt(abs(l)) * (z * v[0] + e * v[1]) for l, v in zip(ev[::-1], V.T[::-1])]; assert ev[0] < 0 < ev[1] and np.allclose(A @ A.T - B @ B.T, K)
                    else: A, B = a, b
                    f = top_blend(K); s = np.diag(K).max(); p = best_pair(K); f = max(f, s, p); g = (A ** 2).sum(1).argmax(); assert f - K[g, g] <= (B[g] ** 2).sum() + 1e-9; x.append([(f - s) / f, (f - p) / f, (B[g] ** 2).sum() / (A[g] ** 2).sum(), f / np.log(n)])
                x = np.median(x, 0); row.append(f'n={n}: single {x[0]:.3f} pair {x[1]:.4f} bound {x[2]:.2f} win/log n {x[3]:.3f}')
            print(f'  m={m:2d} r={r}: ' + ' | '.join(row), flush=True)
    for cut in (50000, 200000):
        D = json.load(open(f'results/states_{cut}_confirmation.json')); p = np.array(D['prevalence'])
        for v, W in D['versions'].items():
            L, B = [], []
            for q in W['pairs']:
                U, P = pencil(np.array(W['X'][q['A']]), np.array(W['X'][q['B']]), p); w = np.array(q['w']); w /= w.sum(); t = q['best']; M = (U - t * P + (U - t * P).T) / 2; n = len(M); C = np.eye(n) - np.outer(np.ones(n), w); ev, V = np.linalg.eigh(C @ M @ C.T)
                neg = (V * np.minimum(ev, 0)) @ V.T; pos = (V * np.maximum(ev, 0)) @ V.T; lin = 2 * C @ M @ w; c = np.diag(pos) + lin; g = c.argmax(); assert abs(np.diag(M) - c - np.diag(neg) - w @ M @ w).max() < 1e-9
                L.append(q['best'] - q['best1']); B.append(-neg[g, g] / P[g, g])                    # value of group g is at least t - bound
            L, B = np.array(L), np.array(B); print(f'{cut} {v:<6}: loss of the best single state, median {np.median(L):.5f}, largest {L.max():.4f}; bound, median {np.median(B):.5f}, largest {B.max():.4f}; bound holds {bool((B >= L - 1e-6).all())}', flush=True)
