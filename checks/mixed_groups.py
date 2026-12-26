"""The family of ten groups in lean/BlendAudit/MixedGroups.lean, checked in exact fractions by a second method: nine points and one law on two places.
1. every blend of three groups stays further from the blend w than 54671/3600000, the exact minimum over all faces;
2. the value V_3 of the game is at most that number: a mixed strategy on pairs of levels from a linear program, then exact; between multiples of 1/120 the payoff is convex, so its largest value is at one of them;
3. the best family of points with as many groups found by a search stays below, and for k = 2 and 4 one mixed group did not help (search in the text, not repeated here)."""
import itertools, re
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
W = [188, 24, 214, 21, 33, 27, 82, 27, 202, 181]; L = [24, 143, 88, 82, 69, 69, 63, 62, 59, 140, 201]; AT = [0, 3, 4, 5, 6, 7, None, 8, 9, 11]; LINE = Fr(54671, 3600000)
P = [[100 if i == a else 0 for i in range(12)] if a is not None else [{2: 29, 10: 71}.get(i, 0) for i in range(12)] for a in AT]
def least(k):
    n = len(W); F = [[Fr(sum(r[:j + 1]), 100) for j in range(11)] for r in P]; w = [Fr(x, sum(W)) for x in W]; Fw = [sum(w[g] * F[g][j] for g in range(n)) for j in range(11)]
    G = [[sum(L[j] * (F[a][j] - Fw[j]) * (F[b][j] - Fw[j]) for j in range(11)) / sum(L) for b in range(n)] for a in range(n)]; best = None
    for m in range(1, k + 1):
        for S in itertools.combinations(range(n), m):                                    # stationary point on the face S by elimination
            M = [[G[a][b] for b in S] + [Fr(1)] for a in S]; ok = True
            for i in range(m):
                r = next((r for r in range(i, m) if M[r][i] != 0), None)
                if r is None: ok = False; break
                M[i], M[r] = M[r], M[i]; M[i] = [x / M[i][i] for x in M[i]]
                for r in range(m):
                    if r != i and M[r][i]: M[r] = [x - M[r][i] * y for x, y in zip(M[r], M[i])]
            if ok and all(M[i][m] >= 0 for i in range(m)): v = 1 / sum(M[i][m] for i in range(m)); best = v if best is None else min(best, v)
    return best
def value(n=60):
    u = np.arange(2 * n + 1); T = np.array([(a, b) for a in range(n // 10, n // 2 + 1) for b in range(a + n // 10, n - n // 10 + 1) if abs(a + b - n) <= n // 3]); pay = np.minimum(np.minimum(u, 2 * n - u)[:, None], abs(u[:, None, None] - 2 * T[None]).min(2)) ** 2
    q = linprog(np.r_[np.zeros(len(T)), 1], A_ub=np.c_[pay / n ** 2, -np.ones(len(u))], b_ub=np.zeros(len(u)), A_eq=np.r_[np.ones(len(T)), 0][None], b_eq=[1], bounds=(0, None), method='highs').x[:-1]; q = np.round(q * 1e4).astype(int); return Fr(int((pay @ q).max()), int(q.sum()) * 4 * n * n)
if __name__ == '__main__':
    s = open('lean/BlendAudit/MixedGroups.lean').read(); assert str(W) in s and str(L) in s and all(str(r) in s for r in P)
    d, v = least(3), value(); print(f'108 x squared distance that three of the ten groups must leave: {float(108 * d):.5f}; 108 V_3 is at most {float(108 * v):.5f}; line between them {float(108 * LINE):.5f}'); assert v <= LINE < d
