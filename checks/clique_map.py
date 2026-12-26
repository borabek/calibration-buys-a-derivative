"""The hardness map in exact fractions. A K x K matrix M with entries at most R becomes two scores on the grid j/(4K), calibrated in
each of K groups with outcome rate 1/2, such that AUROC_B - AUROC_A = v'Mv / (8 K^3 (R+1)^2) on every blend v.
For a graph and M = adjacency - (2k-3)/(2k-1), B wins on some blend exactly when the graph has a clique of k vertices."""
from fractions import Fraction as F
from itertools import combinations
import random
rnd = random.Random(5); PAT = (1, -1, -1, 1)

def table(M, R, sgn):
    K = len(M); n = 4 * K; out = []
    for g in range(K):
        lev = [F(2 * j + 1, 2 * n) + F(1, 1) / (2 * n * (R + 1)) * (M[g][j // 4] + sgn * (g == j // 4)) * PAT[j % 4] for j in range(n)]
        G = [F(0)] + lev + [F(1)]; m = [G[s + 1] - G[s] for s in range(n + 1)]
        assert min(m) >= 0 and sum(m) == 1 and sum(F(s, n) * z for s, z in enumerate(m)) == F(1, 2); out.append(m)
    return out

def auroc(T, v):
    n = len(T[0]) - 1; m = [sum(v[g] * T[g][s] for g in range(len(v))) for s in range(n + 1)]
    P = [F(s, n) * z for s, z in enumerate(m)]; N = [z - y for z, y in zip(m, P)]; below = F(0); tot = F(0)
    for p, q in zip(P, N): tot += p * (below + q / 2); below += q
    return tot / (sum(P) * sum(N))

def blend(K): 
    v = [F(rnd.choice((0, 0, 1, 2, 3))) for _ in range(K)]; v[rnd.randrange(K)] += 1; return [z / sum(v) for z in v]
def quad(M, v): return sum(v[i] * v[j] * M[i][j] for i in range(len(v)) for j in range(len(v)))

for _ in range(60):
    K = rnd.randint(1, 5); M = [[F(rnd.randint(-9, 9), rnd.randint(1, 5)) for _ in range(K)] for _ in range(K)]; R = max(abs(z) for r in M for z in r)
    A, B = table(M, R, 1), table(M, R, -1)
    for _ in range(3): v = blend(K); assert auroc(B, v) - auroc(A, v) == quad(M, v) / (8 * K ** 3 * (R + 1) ** 2)
print("60 random matrices, not symmetric: AUROC difference = v'Mv / (8 K^3 (R+1)^2) on every blend tried")

yes = no = 0; tight = 0
for _ in range(150):
    K = rnd.randint(2, 7); pr = rnd.choice((.3, .5, .8)); E = [[0] * K for _ in range(K)]
    for i, j in combinations(range(K), 2): E[i][j] = E[j][i] = int(rnd.random() < pr)
    om = max(r for r in range(1, K + 1) for c in combinations(range(K), r) if all(E[i][j] for i, j in combinations(c, 2)))
    for k in range(2, K + 1):
        M = [[E[i][j] - F(2 * k - 3, 2 * k - 1) for j in range(K)] for i in range(K)]; A, B = table(M, 1, 1), table(M, 1, -1); D = 16 * K * (2 * k - 1)
        assert all((z * D).denominator == 1 for T in (A, B) for r in T for z in r)
        d = lambda v: auroc(B, v) - auroc(A, v)
        cl = next(c for c in combinations(range(K), min(om, k)) if all(E[i][j] for i, j in combinations(c, 2))); v = [F(i in cl, len(cl)) for i in range(K)]
        if om >= k: assert d(v) == F(1, 32 * K ** 3 * k * (2 * k - 1)); yes += 1
        else:
            b = F(-1, 32 * K ** 3 * (k - 1) * (2 * k - 1)); assert d(v) <= b and all(d(blend(K)) <= b for _ in range(4)); no += 1; tight += d(v) == b
print(f"150 graphs: with a k-clique B wins by exactly 1/(32 K^3 k(2k-1)) on it ({yes} cases); without one B loses on every blend tried\n"
      f"by at least 1/(32 K^3 (k-1)(2k-1)) ({no} cases, equality in {tight}); all masses are multiples of 1/(16 K(2k-1))")
print("all checks passed")
