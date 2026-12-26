"""Adaptive certificate: gap <= 2 * (radius of B's curves around an affine space of dimension k-1)^2 at prevalence 1/2."""
import sys
import numpy as np
from common import *
rng = np.random.default_rng(5); N = 60; K = 11; wrong = 0
for rough in (False, True):
    G = []; C = []; bad = 0
    for _ in range(60):
        a = np.array([curve(random_law(rng, N, rough)) for _ in range(K)]); b = np.array([curve(random_law(rng, N, rough)) for _ in range(K)])
        f = face_maxima(2 * (a @ a.T - b @ b.T)); gap = f[-1] - f
        c = b - b.mean(0); V = np.linalg.svd(c, full_matrices=False)[2]
        cert = np.array([2 * ((c - c @ V[:r].T @ V[:r]) ** 2).sum(1).max() for r in range(K)])
        bad += (gap > cert + 1e-10).sum(); G.append(gap); C.append(cert)
    G, C = np.array(G), np.array(C); print('rough' if rough else 'smooth', 'violations', bad); wrong += bad
    print('  k           ', *[f'{k:8d}' for k in range(1, 8)]); print('  largest gap ', *[f'{v:8.1e}' for v in G.max(0)[:7]])
    print('  median cert ', *[f'{v:8.1e}' for v in np.median(C, 0)[:7]])
sys.exit(bool(wrong))
