"""The bounds for missing people (design_covered, precision_covered) on random and on searched populations: they must hold in all, and the search shows how close one gets.
AUROC: 1 - (1 - t) / (1 + e)^2. Average precision with tied people flagged together: t + 2 e + spill(e) + spill(h), new positives at most e and new negatives at most h times the positives."""
import numpy as np
spill = lambda x: x * np.log1p(1 / x)
def ap(P, N): U, V = np.cumsum(P), np.cumsum(N); return (P * np.divide(U, U + V, out=np.zeros_like(U), where=U + V > 0)).sum() / U[-1]
def auc(P, N): return (P * (np.r_[np.cumsum(N[::-1])[::-1][1:], 0] + N / 2)).sum() / P.sum() / N.sum()       # values from the highest to the lowest
if __name__ == '__main__':
    rng = np.random.default_rng(7); Q = 8; least = {'auroc': 9., 'ap': 9.}; share = {'auroc': 0., 'ap': 0.}
    def gap(m, T): f = auc if m == 'auroc' else ap; return f(T[0].sum(0), T[1].sum(0)) - f(T[0].sum(1), T[1].sum(1))
    for trial in range(1500):
        T = rng.dirichlet(np.full(2 * Q * Q, rng.choice([.05, .3, 1.]))).reshape(2, Q, Q) + 1e-12; e, h = np.exp(rng.uniform(np.log(1e-3), 0, 2)); p, n = T.sum((1, 2))
        for m in ('auroc', 'ap'):
            size = (e * p, (e * n if m == 'auroc' else h * p)); t = gap(m, T); top = 1 - (1 - t) / (1 + e)**2 if m == 'auroc' else t + 2 * e + spill(e) + spill(h); best = t
            for _ in range(12):                                    # new people at one place each: a random one, and the worst corner for the first score
                X = T.copy(); i, j = rng.integers(Q, size=2), rng.integers(Q, size=2); worst = rng.random() < .3
                X[0][(Q - 1, 0) if worst else tuple(i)] += size[0]; X[1][(0, Q - 1) if worst else tuple(j)] += size[1]; best = max(best, gap(m, X))
            least[m] = min(least[m], top - best); share[m] = max(share[m], (best - t) / (top - t))
    print('missing people, 1500 populations:', ', '.join(f'{m} least distance to the bound {least[m]:.1e}, largest part of the allowance used {share[m]:.2f}' for m in least)); assert min(least.values()) >= -1e-12
