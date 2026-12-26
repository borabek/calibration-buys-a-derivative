"""Scores with L distinct values: blends of 2L groups always reach the maximum. Arbitrary calibration and prevalence."""
import itertools, os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'study'))
from blend_audit import value

np.seterr(all='ignore')                                       # singular faces are skipped

def best_by_size(U, P):
    """maximum of w'Uw / w'Pw over blends of exactly the faces of each size, by Dinkelbach on stationary points"""
    K = len(U); out = []
    for k in range(1, K + 1):
        t = (np.diag(U) / np.diag(P)).max()
        while True:
            M = U - t * P; top, tw = 1e-14, None
            for r in range(2, k + 1):
                for S in itertools.combinations(range(K), r):
                    try: z = np.linalg.solve(M[np.ix_(S, S)], np.ones(r)); z = z / z.sum()
                    except np.linalg.LinAlgError: continue
                    v = z @ M[np.ix_(S, S)] @ z
                    if z.min() >= 0 and v > top: top, tw = v, (S, z)
            if tw is None: break
            w = np.zeros(K); w[list(tw[0])] = tw[1]; t = value(U, P, w)
        out.append(t)
    return np.array(out)

rng = np.random.default_rng(3); K = 7
for L in (2, 3):
    big = np.zeros(K); need = np.zeros(K + 1, int)
    for _ in range(60 if L == 2 else 40):
        X = []; p = rng.uniform(.1, .9, K)
        for _m in range(2):
            pos = rng.dirichlet(np.ones(L) * .5, K) * p[:, None]; neg = rng.dirichlet(np.ones(L) * .5, K) * (1 - p)[:, None]
            X.append(pos @ (np.cumsum(neg, 1) - neg / 2).T)
        U = X[1] - X[0]; b = best_by_size((U + U.T) / 2, (np.outer(p, 1 - p) + np.outer(1 - p, p)) / 2); g = b[-1] - b
        big = np.maximum(big, g); need[int((g > 1e-9).sum()) + 1] += 1
    assert big[2 * L - 1] < 1e-9
    print(f'L={L}: largest hidden gap by k=1..7:', ' '.join('%.1e' % v for v in big), '| blends needed (1..7):', need[1:].tolist())
