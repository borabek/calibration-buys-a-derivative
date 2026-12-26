"""Theorem thm:continuous: continuous measures of calibration do not buy the derivative.
The exact reversal for uncalibrated scores (Proposition prop:calerr (c) with eps = 1, rate 1/2) is moved into [1/2 - delta, 1/2 + delta] by an increasing affine map.
For k = 1..8 and delta in {0.2, 0.05, 0.01, 0.001} this checks, independently of the Lean proof:
  - the AUROC is the same before and after the map on 400 random blends and on all blends of at most k groups found by a search (exact pair formula)
  - B wins on no blend of at most k groups, and by 1/(4k) on the uniform blend
  - every person is within delta of the calibrated constant 1/2, so the distance to calibration is at most delta
  - the smooth calibration error, computed exactly by a linear program over all 1-Lipschitz test functions bounded by 1, is at most 2 delta in every group
  - the expected calibration error (the measure of the law) stays large: at least 1/2 - delta for score A in every group."""
import itertools, sys
import numpy as np
from scipy.optimize import linprog

def family(k):
    """2k groups at rate 1/2. Values: u_i < v_i increasing, inside [0, 1/2); B uses 0 and 1. Masses: pos[g, s], neg[g, s]."""
    K = 2 * k; u = np.array([(2 * i) / (4 * K) for i in range(K)]); v = np.array([(2 * i + 1) / (4 * K) for i in range(K)])
    xA = np.r_[u, v]; posA = np.zeros((K, 2 * K)); negA = np.zeros((K, 2 * K))
    for i in range(K): negA[i, i] = .5; posA[i, K + i] = .5
    eta = 1 - 1 / k; xB = np.array([0., 1.]); posB = np.tile([.5 * eta, .5 * (1 - eta)], (K, 1)); negB = np.tile([.5, 0.], (K, 1))
    return (xA, posA, negA), (xB, posB, negB)
def auroc(x, pos, neg, w):
    P, N = w @ pos, w @ neg; c = (x[:, None] > x[None]) + .5 * (x[:, None] == x[None]); p = P.sum(); return float(P @ c @ N / (p * (1 - p)))
def squeeze(x, d): return .5 - d + 2 * d * x
def smooth_error(x, pos, neg, g):
    """max over f with |f(x_s) - f(x_t)| <= |x_s - x_t| and |f| <= 1 of sum_s e_s f(x_s), e_s = pos - x beta; and the same for -e"""
    e = pos[g] - x * (pos[g] + neg[g]); n = len(x); rows, rhs = [], []
    for s, t in itertools.permutations(range(n), 2):
        r = np.zeros(n); r[s], r[t] = 1, -1; rows.append(r); rhs.append(abs(x[s] - x[t]))
    out = []
    for sign in (1, -1):
        res = linprog(-sign * e, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(-1, 1)] * n, method='highs'); assert res.status == 0; out.append(-res.fun)
    return max(out)
def blends(K, k, rng, n=400):
    for _ in range(n):
        m = rng.integers(1, K + 1); w = np.zeros(K); j = rng.choice(K, m, replace=False); w[j] = rng.dirichlet(np.ones(m)); yield w
if __name__ == '__main__':
    rng = np.random.default_rng(0); bad = 0; worst_smooth = 0
    for k in range(1, 9):
        (xA, pA, nA), (xB, pB, nB) = family(k); K = 2 * k
        for d in (.2, .05, .01, .001):
            yA, yB = squeeze(xA, d), squeeze(xB, d)
            for w in blends(K, k, rng):
                a0, b0, a1, b1 = auroc(xA, pA, nA, w), auroc(xB, pB, nB, w), auroc(yA, pA, nA, w), auroc(yB, pB, nB, w); f = .5 * (1 / k - w @ w)
                bad += abs(a0 - a1) > 1e-12 or abs(b0 - b1) > 1e-12 or abs(b1 - a1 - f) > 1e-12
                if (w > 0).sum() <= k: bad += b1 - a1 > 1e-12
            for S in itertools.combinations(range(K), min(k, K)):              # equal blends of every set of k groups
                w = np.zeros(K); w[list(S)] = 1 / len(S); bad += auroc(yB, pB, nB, w) - auroc(yA, pA, nA, w) > 1e-12
                if len(S) > 200: break
            w = np.full(K, 1 / K); bad += abs(auroc(yB, pB, nB, w) - auroc(yA, pA, nA, w) - 1 / (4 * k)) > 1e-12
            bad += max(np.abs(yA - .5).max(), np.abs(yB - .5).max()) > d + 1e-15
            for g in range(K):
                sA, sB = smooth_error(yA, pA, nA, g), smooth_error(yB, pB, nB, g); worst_smooth = max(worst_smooth, sA / d, sB / d); bad += max(sA, sB) > 2 * d + 1e-12
                eA = np.abs(pA[g] - yA * (pA[g] + nA[g])).sum(); bad += eA < .5 - d - 1e-12
        print(f'k = {k}: AUROC unchanged by the map, B wins 1/(4k) = {1 / (4 * k):.5f} on the uniform blend and never on k groups; ECE of A at least 1/2 - delta in every group', flush=True)
    print(f'largest smooth calibration error / delta: {worst_smooth:.3f} (bound 2)')
    print('ok' if bad == 0 else f'FAILED in {bad} cases'); sys.exit(1 if bad else 0)
