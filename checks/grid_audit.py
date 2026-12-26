"""Audits whose blends have weights that are multiples of 1/k.
Part 1: three cyclic orders of the leaves of the ternary tree of depth h. For any odd integers on the leaves with total z, the mean square over the three orders and all
leaves of the prefix sum (the leaf itself counted one half) is at least (8 h + 1 - z^2) / 108 + z^2 / 4.
Part 2: the family of the theorem with 2k groups, the first 3^h of them leaves of the tree, in exact fractions, on all blends of the grid for k = 2, 3, 4, 5."""
import itertools, random
from fractions import Fraction as F
import numpy as np
def orders(h):
    out = []
    for s in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        o = [()]
        for _ in range(h): o = [a + (c,) for a in o for c in s]
        out.append([sum(c * 3 ** (h - 1 - i) for i, c in enumerate(l)) for l in o])
    return np.array(out)
def mean_square(x, O): y = x[O]; return float(((np.cumsum(y, 1) - y / 2) ** 2).mean())
def bound(h, z): return (8 * h + 1 - z * z) / 108 + z * z / 4
def descend(h, O, rng, sweeps):
    n = 3 ** h; x = rng.choice([-1, 1], n); best = mean_square(x, O)
    for T in np.geomspace(.3, .001, sweeps):
        for _ in range(n):
            i = rng.integers(n); y = x.copy(); y[i] += rng.choice([-2, 2])
            if rng.random() < .5: y[rng.integers(n)] *= -1
            v = mean_square(y, O)
            if v < best or rng.random() < np.exp((best - v) / T): x, best = y, v
    return best, int(x.sum())
def family(k):
    """laws of A and B by group: dictionaries score -> mass, all calibrated with outcome rate 1/2"""
    n = 2 * k; h = max(i for i in range(9) if 3 ** i <= n - 1); O = orders(h); rank = [[0] * n for _ in range(3)]
    for s in range(3):
        for r, g in enumerate(O[s]): rank[s][g] = r
        for g in range(3 ** h, n): rank[s][g] = g
    B = []
    for g in range(n):
        d = {}
        for s in range(3):
            x = F(s, 6) + F(2 * rank[s][g] + 1, 12 * n)
            for y in (x, 1 - x): d[y] = d.get(y, 0) + F(1, 6)
        B.append(d)
    return n, h, B
def cdf_gram(L):
    """matrix of the integrals of (F_g - 1/2)(F_h - 1/2)"""
    P = sorted({0, 1} | {x for d in L for x in d}); f = [[sum(m for x, m in d.items() if x <= p) - F(1, 2) for p in P[:-1]] for d in L]; l = [b - a for a, b in zip(P, P[1:])]
    return [[sum(u * v * w for u, v, w in zip(a, b, l)) for b in f] for a in f]
if __name__ == '__main__':
    rng = np.random.default_rng(0)
    for h in range(1, 7):
        O = orders(h); worst = min(mean_square(x, O) - bound(h, x.sum()) for x in (rng.choice([-3, -1, 1, 3], 3 ** h, p=[.05, .45, .45, .05]) for _ in range(300))); assert worst > 0
        print(f'depth {h}: 300 random colourings, least excess over the bound {worst:.3f}' + (f', annealed minimum {min(descend(h, O, rng, 60)[0] for _ in range(3)):.3f} against {(8 * h + 1) / 108:.3f}' if h < 5 else ''), flush=True)
    for k in (2, 3, 4, 5):
        n, h, B = family(k); G = cdf_gram(B); N = sum(map(sum, G)) / n ** 2; l = [sum(r) / n for r in G]; r0 = F(19, 50); a = [r0 + (x - N) / r0 for x in l]; assert all(0 <= x <= F(1, 2) for x in a) and N < r0 ** 2
        def delta(v): return 2 * (sum(x * y for x, y in zip(a, v)) ** 2 - sum(G[i][j] * v[i] * v[j] for i in range(n) for j in range(n) if v[i] and v[j]))
        top = delta([F(1, n)] * n); best = max(delta([F(c.count(g), k) for g in range(n)]) for c in itertools.combinations_with_replacement(range(n), k))
        print(f'k = {k}, {n} groups: win on the uniform blend {float(top):.6f}, best grid blend {float(best):.6f}, gap {float(top - best):.6f}, proved {float(F(8 * h + 1, 62500 * k * k)):.7f}'); assert top - best >= F(8 * h + 1, 62500 * k * k)
        # direct count of the AUROC on one random blend
        v = [F(random.randint(0, 3)) for _ in range(n)]; s = sum(v) or 1; v = [x / s for x in v] if sum(v) else [F(1, n)] * n
        def auc(L):
            m = {}
            for w, d in zip(v, L):
                for x, q in d.items(): m[x] = m.get(x, 0) + w * q
            return sum(p * x * q * (1 - y) * (1 if x > y else F(1, 2) if x == y else 0) for x, p in m.items() for y, q in m.items()) * 4
        A = [{F(0): F(1, 2) - x, F(1, 2): 2 * x, F(1): F(1, 2) - x} for x in a]; assert auc(B) - auc(A) == delta(v)
    # the reversal: half of the people keep a compressed score, the others get a common part that favours A by exactly the best grid value
    k = 2; n, h, B = family(k); G = cdf_gram(B); N = sum(map(sum, G)) / n ** 2; a = [r0 + (sum(r) / n - N) / r0 for r in G]; A = [{F(0): F(1, 2) - x, F(1, 2): 2 * x, F(1): F(1, 2) - x} for x in a]
    def auc2(L, v):
        m = {}
        for w, d in zip(v, L):
            for x, q in d.items(): m[x] = m.get(x, 0) + w * q
        return sum(p * x * q * (1 - y) * (1 if x > y else F(1, 2) if x == y else 0) for x, p in m.items() for y, q in m.items()) * 4
    grid = [[F(c.count(g), k) for g in range(n)] for c in itertools.combinations_with_replacement(range(n), k)]; tau = max(auc2(B, v) - auc2(A, v) for v in grid); assert 0 < tau <= F(1, 8)
    def half(L, common):
        out = []
        for d in L:
            e = {F(1, 4) + x / 2: q / 2 for x, q in d.items()}
            for x, q in common.items(): e[x] = e.get(x, 0) + q / 2
            out.append(e)
        return out
    B2, A2 = half(B, {F(1, 8): F(1, 2), F(7, 8): F(1, 2)}), half(A, {F(1, 8) + s * tau: F(1, 4) for s in (1, -1)} | {F(7, 8) + s * tau: F(1, 4) for s in (1, -1)})
    D = [auc2(B2, v) - auc2(A2, v) for v in grid]; u = [F(1, n)] * n; win = auc2(B2, u) - auc2(A2, u); assert max(D) == 0 and all(d == (auc2(B, v) - auc2(A, v) - tau) / 8 for d, v in zip(D, grid)) and win >= F(9, 500000 * k * k)
    print(f'reversal for k = 2: B never wins on the {len(grid)} grid blends and wins by {float(win):.6f} on the uniform one, exact')
    print('all hold')
