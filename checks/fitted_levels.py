"""Tests Proposition prop:fitted: three ways to fit the levels to the groups, and why none of them proves Conjecture conj:circle.

Part 1: a neighbour of every family in which every blend matches the same k levels, so free levels are no condition.
Part 2: the linear majorant, with the best of all levels, picks a group at 3/2 of the conjectured value although w is a group itself.
Part 3: k + 1 equal points, any k levels with independent conditions: laws with mean w on the matched blends. For more points and k = 6 some levels are good enough.
Part 4: 3k/2 equal points and evenly spaced levels, even k: the same at every shift.
Parts 1 and 2 and the first half of part 3 use exact fractions. All results are multiplied by 12 k^2, so the conjecture is the number 1."""
import itertools, random, time
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

random.seed(20261228); rng = np.random.default_rng(20261228); t0 = time.time()
var = lambda h, l: sum(a * x * x for a, x in zip(l, h)) - sum(a * x for a, x in zip(l, h)) ** 2

# Part 1: k new places after the last one, with the same mass eps/k for every group
split = lambda n: (lambda x: [Q(a, sum(x)) for a in x])([random.randint(1, 30) for _ in range(n)])
for _ in range(200):
    k, N, P = random.randint(1, 5), 7, 6; eps = Q(random.randint(1, 99), 100); M = [split(P) for _ in range(N)]; l = split(P); w = split(N); v = split(N)
    cut = Q(1, 3); new = l[:-1] + [l[-1] * cut] + [l[-1] * (1 - cut) / k] * k  # the arcs after the old and the new places
    F = lambda u, G: list(itertools.accumulate(sum(a * g[i] for a, g in zip(u, G)) for i in range(len(G[0])))); G = [[(1 - eps) * x for x in g] + [eps / k] * k for g in M]
    d = [a - b for a, b in zip(F(v, G), F(w, G))]; assert d[-k:] == [0] * k and len(set(F(w, G)[-k:])) == k
    assert var(d, new) == (1 - eps) ** 2 * var([a - b for a, b in zip(F(v, M), F(w, M))], l)
print('free levels: in 200 families every blend matches the same k levels, and every distance changes by the factor (1 - eps)^2 exactly', flush=True)

# Part 2
eps = Q(1, 100)
for k in (2, 4, 6):
    n = 2 * k; w = [x / n for x in [1 - eps, 1 + eps, 1 + eps, 1 - eps] * (k // 2)]; h = [Q(0), Q(1, k), Q(1, k), Q(0)] * (k // 2); assert sum(w) == sum(h) == 1
    y = list(itertools.accumulate(w)); f = list(itertools.accumulate(h)); l = [Q(1, n)] * n

    def major(g, tops):
        """The majorant for the law with distribution function g; the levels are the heights of F_w after the places in tops. None if g does not match."""
        lev = [y[i] for i in tops]; c0 = g[tops[0]] - lev[0]
        if any(g[i] - x != c0 for i, x in zip(tops, lev)): return None
        s = Q(0)
        for i in range(n):
            j = sum(t <= i for t in tops); c = lev[j - 1] - (j == 0); d = lev[j % k] + (j == k); s += (y[i] - c) ** 2 + (g[i] - c0 - c) * (c + d - 2 * y[i])
        return s / n
    sets = list(itertools.combinations(range(n), k)); a = min(major(y, t) for t in sets); b = min(x for t in sets if (x := major(f, t)) is not None); r = var([p - q for p, q in zip(f, y)], l)
    assert b < a and b == r == (1 - eps) ** 2 / (8 * k * k)
    print(f'linear majorant, k={k}: group w has {float(12 * k * k * a):.4f}, the other group {float(12 * k * k * b):.4f}, and that is its distance', flush=True)
# Levels between the heights of F_w never help w: the majorant of w is linear in each level between two heights.
for _ in range(20000):
    k = random.choice((2, 4)); n = 2 * k; w = np.tile([.99, 1.01, 1.01, .99], k // 2) / n; y = np.cumsum(w); lev = np.sort(rng.random(k)); j = np.searchsorted(lev, y, side='right')
    c = np.where(j == 0, lev[-1] - 1, lev[j - 1]); d = np.where(j == k, lev[0] + 1, lev[j % k]); assert ((y - c) * (d - y)).mean() > .99 ** 2 / (8 * k * k)


# Part 3
def kernel(R, n):
    A = [r[:] for r in R]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]: q = A[i][c]; A[i] = [x - q * z for x, z in zip(A[i], A[r])]
        piv.append(c); r += 1
    if r < n - 1: return None
    f = next(c for c in range(n) if c not in piv); d = [Q(0)] * n; d[f] = Q(1)
    for i, c in enumerate(piv): d[c] = -A[i][f]
    return d


for k in (2, 3, 4):
    n = k + 1; least = 9; count = 0
    while count < 6000:
        L = sorted(Q(x, 60) for x in random.sample(range(60 * n), k)); share = lambda a, b, i: max(Q(0), min(b, Q(i + 1)) - max(a, Q(i)))
        d = kernel([[Q(1)] * n] + [[share(a, b, i) for i in range(n)] for a, b in zip(L, L[1:])], n)
        if d is None: assert k > 2; continue
        count += 1; c = var(list(itertools.accumulate(d)), [Q(1, n)] * n) / (n * n * max(d) * -min(d)); assert c >= Q(2, 3 * n ** 3); least = min(least, c)
    assert Q(8 * k * k, n ** 3) > 1
    print(f'laws with mean w, {n} points, k={k}: at least {float(12 * k * k * least):.4f} over {count} sets of levels; proved {8 * k * k}/{n ** 3} = {8 * k * k / n ** 3:.4f}', flush=True)



def least_law(n, k, lam):
    """Least mean over the laws with mean w on the blends of k of n equal points that match the levels lam (in units of 1/n), times 12 k^2."""
    I = np.array(list(itertools.combinations(range(n), k))); F = np.triu(np.ones((n, n))); q = np.floor(lam + 1e-12).astype(int); g = np.arange(n)[:, None]; T = np.where(g < q, 1., np.where(g == q, lam - q, 0.))
    A = np.vstack([np.ones(n), (T[:, 1:] - T[:, :1]).T]); b = np.r_[1, (lam[1:] - lam[0]) / n]; B = np.swapaxes(A.T[I], 1, 2); ok = np.abs(np.linalg.det(B)) > 1e-10
    x = np.linalg.solve(B[ok], np.broadcast_to(b[:, None], (ok.sum(), k, 1)))[..., 0]; g = (x > -1e-9).all(1); V = np.zeros((g.sum(), n)); np.put_along_axis(V, I[ok][g], x[g], 1)
    e = V @ F - np.arange(1, n + 1) / n; r = linprog((e ** 2).mean(1) - e.mean(1) ** 2, A_eq=V.T, b_eq=np.full(n, 1 / n), bounds=(0, None), method='highs'); assert r.status == 0; return 12 * k * k * r.fun


for n, lam in ((9, [1.555, 2.547, 3.978, 4.049, 6.533, 8.673]), (10, [1.354, 3.669, 4.275, 6.283, 8.653, 9.289])):
    a = least_law(n, 6, np.array(lam)); assert a < 1; print(f'laws with mean w, {n} points, k=6: {a:.4f} at the levels {lam}/{n}', flush=True)

# Part 4
for i in range(501):
    t = Q(i, 1000); K = (Q(1, 2) + t) / (1 - t); A = (Q(1, 2) + t) ** 2 + (Q(1, 2) - t) ** 2 + t * t * K * K; B = t * K - 2 * t; assert (A / 3 - B * B / 9) / K >= Q(2, 9)
    assert not 0 < i < 500 or (Q(1, 2) - t) / K + t * K < 1
for k in (2, 4, 6):
    n = 3 * k // 2; out = [least_law(n, k, (s / 60 + np.arange(k)) * n / k) for s in range(60)]
    assert min(out) > 32 / 27 - 1e-9
    print(f'laws with mean w, {n} points, evenly spaced levels, k={k}: between {min(out):.4f} and {max(out):.4f} over 60 shifts; proved 32/27 = {32 / 27:.4f}', flush=True)

# Three points and k = 2: the three pairs with equal weights have mean w, each matches its own levels
pairs = [[Q(1, 2) if i != j else Q(0) for i in range(3)] for j in range(3)]; c = sum(var(list(itertools.accumulate(x - Q(1, 3) for x in p)), [Q(1, 3)] * 3) for p in pairs) / 3
assert 48 * c == Q(8, 9)
print(f'three points, a law on pairs without common levels: {float(48 * c):.4f}\nno violation ({time.time() - t0:.0f} s)')
