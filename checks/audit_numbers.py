"""Audit numbers: a difference of metrics that is a sum of r ratios N_i(w)/D_i(w) is maximised on at most r groups.

The best pair is computed in closed form and compared with a search over all blends that does not use the theorem.
"""
import numpy as np

def pair_best(N, D):
    """exact best blend of at most two groups. On an edge each ratio has derivative c / D(t)^2, so the stationary points
    solve D_2(t) / D_1(t) = +-sqrt(-c_2 / c_1), a linear equation in t."""
    K = N.shape[1]; single = best = (N / D).sum(0).max(); i, j = np.triu_indices(K, 1)
    f = lambda t: sum((n[i] * (1 - t) + n[j] * t) / (d[i] * (1 - t) + d[j] * t) for n, d in zip(N, D))
    c = [n[j] * d[i] - n[i] * d[j] for n, d in zip(N, D)]
    for sg in (-1, 1):
        with np.errstate(all='ignore'):
            r = sg * np.sqrt(-c[1] / c[0]); t = (r * D[0][i] - D[1][i]) / ((D[1][j] - D[1][i]) - r * (D[0][j] - D[0][i]))
        ok = np.isfinite(t) & (t > 0) & (t < 1)
        if ok.any(): best = max(best, f(np.where(ok, t, 0))[ok].max())
    return single, best

def ascend(N, D, rng, starts=40):
    """independent search over all blends: projected mirror ascent from random starts, no use of the theorem"""
    W = rng.dirichlet(np.ones(N.shape[1]) * .5, starts) + 1e-12; W /= W.sum(1, keepdims=True); val = lambda W: ((W @ N.T) / (W @ D.T)).sum(1); eta = np.full(starts, 1.0); v = val(W)
    for _ in range(1500):
        n, d = W @ N.T, W @ D.T; g = (1 / d) @ N - (n / d**2) @ D; X = W * np.exp(np.clip(eta[:, None] * (g - g.max(1, keepdims=True)), -50, 0)); X /= X.sum(1, keepdims=True)
        u = val(X); up = u >= v; W[up], v[up] = X[up], u[up]; eta = np.where(up, eta * 1.3, eta * .5)
    return v.max()

if __name__ == '__main__':
    rng = np.random.default_rng(4); K = 12
    for name in ('precision', 'F1', 'balanced accuracy'):
        worst = -1; close = hidden = 0; big = 0
        for _ in range(60):
            p = rng.uniform(.05, .95, K); se = rng.uniform(.3, .95, (2, K)); sp = rng.uniform(.3, .95, (2, K))
            tp = se * p; fp = (1 - sp) * (1 - p); tn = sp * (1 - p); pp = tp + fp
            if name == 'precision': N = np.stack([tp[1], -tp[0]]); D = np.stack([pp[1], pp[0]])
            if name == 'F1': N = np.stack([2 * tp[1], -2 * tp[0]]); D = np.stack([pp[1] + p, pp[0] + p])
            if name == 'balanced accuracy': N = np.stack([tp[1] - tp[0], tn[1] - tn[0]]) / 2; D = np.stack([p, 1 - p])
            s, two = pair_best(N, D); full = ascend(N, D, rng); worst = max(worst, full - two); close += full > two - 1e-5; hidden += two > s + 1e-6; big = max(big, two - s)
        assert worst < 1e-9
        print(f'{name:18s} 60 problems, 12 groups: search over all blends never beats the best pair (margin {worst:.0e}) and reaches it in {close}; a win is hidden from single groups in {hidden}, up to {big:.3f}')
    # smallest explicit example: ties in both groups, a win of 0.08 on the half-half blend
    p = np.array([.9, .1]); x = np.array([.09, -.01]); y = np.array([-.01, .09]); f = lambda w: ((w @ x) / (w @ p) + (w @ y) / (w @ (1 - p))) / 2
    print('balanced accuracy example: groups %.3f %.3f, blend %.3f' % (f(np.array([1., 0])), f(np.array([0., 1])), f(np.array([.5, .5]))))
