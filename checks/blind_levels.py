"""Tests Proposition prop:blind: levels that are chosen from F_w alone are not enough, even with the best matched blend.

The blend w is uniform on the circle. The levels cut it into k cells with lengths p_i. There are n main groups, each with one short arc in every cell, and
k - 1 groups that are uniform on one cell. The mains have slightly too little mass in the first k - 1 cells, so a matched blend needs all
k - 1 uniform groups and has room for one main only. All numbers are exact fractions, multiplied by 12 k^2: the conjecture is the number 1."""
import itertools, random, time
from fractions import Fraction as Q
import numpy as np

random.seed(20261229); t0 = time.time()


def solve(rows, rhs):
    """All solutions of a linear system, if it has at most one; None if there is none; 'many' otherwise."""
    A = [r[:] + [b] for r, b in zip(rows, rhs)]; m = len(rows[0]); r = 0; piv = []
    for c in range(m):
        q = next((i for i in range(r, len(A)) if A[i][c]), None)
        if q is None: continue
        A[r], A[q] = A[q], A[r]; A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]: z = A[i][c]; A[i] = [x - z * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
    if any(row[-1] for row in A[r:]): return None
    return [A[i][-1] for i in range(m)] if r == m else 'many'


def family(p, n, place, e):
    """Masses on the k n arcs. place(g, i): the arc of main g in cell i."""
    k = len(p); mains = []
    for g in range(n):
        m = [Q(0)] * (k * n)
        for i in range(k): m[i * n + place(g, i)] = p[i] - e if i < k - 1 else p[i] + (k - 1) * e
        mains.append(m)
    flat = [[Q(1, n) if i * n <= a < (i + 1) * n else Q(0) for a in range(k * n)] for i in range(k - 1)]
    a = p[-1] / (p[-1] + (k - 1) * e); w = [a / n] * n + [p[i] - a * (p[i] - e) for i in range(k - 1)]
    return mains + flat, w


def distance(D, l):
    """Var of the function that is linear on arcs with lengths l and has the values D at their ends."""
    s = sum(x * (a * a + a * b + b * b) / 3 for x, a, b in zip(l, D, D[1:])); m = sum(x * (a + b) / 2 for x, a, b in zip(l, D, D[1:])); return s - m * m


def least(p, n, place, e):
    k = len(p); G, w = family(p, n, place, e); l = [x / n for x in p for _ in range(n)]; N = len(G)
    assert sum(w) == 1 and min(w) > 0 and all(sum(g) == 1 and min(g) >= 0 for g in G) and all(sum(x * g[a] for x, g in zip(w, G)) == l[a] for a in range(k * n))
    cell = [[sum(g[i * n:(i + 1) * n]) for g in G] for i in range(k)]; found = {}
    for I in itertools.combinations(range(N), k):
        v = solve([[cell[i][g] for g in I] for i in range(k)], p)
        if v is None: continue
        assert v != 'many'
        if min(v) < 0: continue
        used = tuple(g for g, x in zip(I, v) if x); assert len(used) == k and sum(g < n for g in used) == 1
        m = [sum(x * G[g][a] for g, x in zip(I, v)) - l[a] for a in range(k * n)]; found[used] = distance([Q(0)] + list(itertools.accumulate(m)), l)
    assert len(found) == n; return 12 * k * k * min(found.values())


def limit(p, n, place):
    """The value for e -> 0, from the formula in the proof."""
    k = len(p); out = []
    for g in range(n):
        m = [Q(1, 2) - Q(2 * place(g, i) + 1, 2 * n) for i in range(k)]
        out.append(sum(x ** 3 * (Q(n - 1, n) ** 2 / 12 + y * y) for x, y in zip(p, m)) - sum(x * x * y for x, y in zip(p, m)) ** 2)
    return 12 * k * k * min(out)


e = Q(1, 10 ** 6)
for k, M in ((2, 4), (3, 3), (4, 2)):
    n = k * M; place = lambda g, i: g % M + M * ((g // M + i) % k); p = [Q(1, k)] * k; a, b = least(p, n, place, e), limit(p, n, place)
    assert b == Q(n - 1, n) ** 2 + 1 - Q(1, k * k) and abs(a - b) < Q(1, 1000)
    print(f'evenly spaced levels, k={k}, {n + k - 1} groups: every matched blend has at least {float(a):.4f}, formula {float(b):.4f}, limit for short arcs {2 - 1 / k ** 2:.4f}', flush=True)
low = 9
for _ in range(60):
    k = random.choice((2, 3)); n = 6; c = sorted(random.sample(range(1, 40), k - 1)); p = [Q(b - a, 40) for a, b in zip([0] + c, c + [40])]
    i1 = max(range(k), key=lambda i: p[i]); i2 = max((i for i in range(k) if i != i1), key=lambda i: p[i]); place = lambda g, i: (g + n // 2 * (i == i2)) % n
    a, b = least(p, n, place, Q(1, 10 ** 7)), limit(p, n, place); assert abs(a - b) < Q(1, 100)
for _ in range(20000):
    k = random.randint(2, 7); x = [random.random() ** random.choice((.2, 1, 3)) for _ in range(k)]; p = [Q(round(1000 * y) + 1) for y in x]; s = sum(p); p = [y / s for y in p]; n = 400
    q = sorted(p); r = 12 * k * k * (sum(y ** 3 for y in p) / 12 + q[-2] ** 3 / 8); low = min(low, (r - 1) * k); assert r >= 1 + Q(3, 16 * k)
print(f'any levels: 60 families agree with the formula; the bound exceeds 1 by at least {float(low):.3f}/k in 20000 cases, proved {3 / 16:.4f}/k')


def free(p, n, place, e):
    """Least distance over all blends of at most k groups, without levels."""
    k = len(p); G, w = family(p, n, place, e); l = np.array([float(x) / n for x in p for _ in range(n)]); H = np.array([[0.] + [float(x) for x in itertools.accumulate(g)] for g in G]) - np.r_[0, np.cumsum(l)]
    dot = lambda a, b: (l * (2 * a[:-1] * b[:-1] + 2 * a[1:] * b[1:] + a[:-1] * b[1:] + a[1:] * b[:-1]) / 6).sum(); m = (l * (H[:, 1:] + H[:, :-1]) / 2).sum(1); N = len(G)
    C = np.array([[dot(H[i], H[j]) for j in range(N)] for i in range(N)]) - np.outer(m, m); out = 9
    for r in range(1, k + 1):
        for I in itertools.combinations(range(N), r):
            K = np.zeros((r + 1, r + 1)); K[:r, :r] = 2 * C[np.ix_(I, I)]; K[r, :r] = K[:r, r] = 1; x = np.linalg.lstsq(K, np.r_[np.zeros(r), 1], rcond=None)[0][:r]
            if x.min() > -1e-9 and abs(x.sum() - 1) < 1e-9: out = min(out, x @ C[np.ix_(I, I)] @ x)
    return 12 * k * k * out


for k, M in ((2, 4), (3, 3), (4, 2)):
    a = free([Q(1, k)] * k, k * M, lambda g, i: g % M + M * ((g // M + i) % k), e); assert a < 1; print(f'the same family without levels, k={k}: some blend has {a:.4f}')
print(f'no violation ({time.time() - t0:.0f} s)')
