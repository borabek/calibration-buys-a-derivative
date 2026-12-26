"""How often do three groups beat every pair among them? All 20,825 triples of the 51 groups, all 56 comparisons, both outcomes and calibrations
(confirmation part of 2018, sample as population). For a triple let t be the best value on its three pairs. Then -(U - t P) is copositive on every face,
and three groups do better exactly when it is not copositive on the triple. Hadeler's criterion for matrices of order three decides this in closed form."""
import itertools, json, sys
import numpy as np
sys.path.insert(0, 'study')
from blend_audit import pencil
T = np.array(list(itertools.combinations(range(51), 3))); i, j, k = T.T
def margin(U, P, t):
    """Hadeler's number for C = -(sym(U) - t P) on every triple; negative means that some blend of the three beats t."""
    def c(a, b): return -((U[a, b] + U[b, a]) / 2 - t * P[a, b])
    a, b, d, x, y, z = c(i, i), c(j, j), c(k, k), c(i, j), c(i, k), c(j, k); ra, rb, rd = (np.sqrt(np.maximum(q, 0)) for q in (a, b, d))
    f = [np.maximum(q, 0) for q in (x + ra * rb, y + ra * rd, z + rb * rd)]
    return ra * rb * rd + x * rd + y * rb + z * ra + np.sqrt(2 * f[0] * f[1] * f[2])
def pair_best(U, P):
    S = (U + U.T) / 2; d = np.diag(S) / np.diag(P); lo = np.maximum(d[:, None], d[None]).copy(); hi = np.ones_like(lo)
    for _ in range(60):                                       # largest t with sym(U - t P) not negative on some blend of the pair
        t = (lo + hi) / 2; a = np.diag(S)[:, None] - t * np.diag(P)[:, None]; b = np.diag(S)[None] - t * np.diag(P)[None]; m = S - t * P; win = m > np.sqrt(np.maximum(a * b, 0)); lo = np.where(win, t, lo); hi = np.where(win, hi, t)
    return lo
if __name__ == '__main__':
    for cut in (50000, 200000):
        d = json.load(open(f'results/states_{cut}_confirmation.json')); p = np.array(d['prevalence'])
        for v, R in d['versions'].items():
            share, gain, pairshare, top = [], [], [], []
            for r in R['pairs']:
                U, P = pencil(np.array(R['X'][r['A']]), np.array(R['X'][r['B']]), p); P = (P + P.T) / 2; B = pair_best(U, P); assert abs(max(B.max(), r['best1']) - r['best2']) < 1e-6
                t = np.maximum(np.maximum(B[i, j], B[i, k]), B[j, k]); d1 = np.diag((U + U.T) / 2) / np.diag(P); single = np.maximum(np.maximum(d1[i], d1[j]), d1[k]); three = margin(U, P, t + 1e-9) < 0
                lo, hi = t.copy(), np.where(three, 1.0, t)
                for _ in range(40): m = (lo + hi) / 2; w = margin(U, P, m) < 0; lo = np.where(w & three, m, lo); hi = np.where(w & three, hi, m)
                share.append(three.mean()); gain.append((lo - t).max()); pairshare.append((t > single + 1e-9).mean()); top.append((t - single).max())
            print(f'{cut} {v:<6}: triples where two beat one: {np.mean(pairshare):.1%}, by at most {max(top):.4f}; where three beat two: {np.mean(share):.2%} (largest over comparisons {max(share):.1%}), by at most {max(gain):.1e}', flush=True)
