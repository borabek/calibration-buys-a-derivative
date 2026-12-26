"""Exploratory: does the DC / South Dakota example hold on the disjoint discovery part, and how noisy is it?"""
import numpy as np
from blend_audit import cross_matrix, pencil, value
d = np.load('data/scores_50000.npz'); w = np.array([.51, .49])
for part, name in ((3, 'confirmation'), (2, 'discovery')):
    for v in ('global', 'local'):
        k = (d['part'] == part) & np.isin(d['state'], (11, 46)); y = d['y'][k]; g = (d['state'][k] == 46).astype(int)
        S = [np.unique(d[f'{m}|{v}'][k], return_inverse=True)[1] for m in ('naive-bayes', 'boosting')]
        def stat(i):
            X = [cross_matrix(s[i], y[i], g[i], 2) for s in S]; U, P = pencil(*X, np.bincount(g[i], y[i]) / np.bincount(g[i])); e = np.diag(U) / np.diag(P); return value(U, P, w), e.max(), value(U, P, w) - e.max()
        rng = np.random.default_rng(1); idx = [np.flatnonzero(g == j) for j in (0, 1)]; b = np.array([stat(np.concatenate([rng.choice(i, len(i)) for i in idx])) for _ in range(1000)])
        a = stat(np.arange(len(y))); print(f'{name:12s} {v:6s} blend {a[0]:.4f}, better of the two states {a[1]:.4f}, extra {a[2]:+.4f}, bootstrap 95% interval of the extra {np.quantile(b[:, 2], .025):+.4f} to {np.quantile(b[:, 2], .975):+.4f}')
