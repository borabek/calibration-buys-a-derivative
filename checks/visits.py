"""Scores that are updated at J visits. Part 1: the formula for the pooled concordance, against a direct count over pairs, in exact fractions.
Part 2: the bound of the proposition on random problems with the same share of people seen in every group. Part 3: scores that are not updated have equal moments."""
import itertools, random
from fractions import Fraction as F
import numpy as np
def law(rnd, L=4):
    m = [F(rnd.randint(1, 9)) for _ in range(L)]; x = [F(rnd.randint(0, 12), 12) for _ in range(L)]; return x, m
def concordance(V):
    num = den = F(0)
    for x, m in V:
        for s, a in zip(x, m):
            for t, b in zip(x, m): num += a * s * b * (1 - t) * (1 if s > t else F(1, 2) if s == t else 0); den += a * s * b * (1 - t)
    return num / den if den else None
def formula(V):
    e = n = F(0)
    for x, m in V:
        M = sum(m); p = sum(a * s for s, a in zip(x, m)); n += p * (M - p); g = sorted({F(0), F(1), *x})
        for a, b in zip(g, g[1:]): f = sum(q for s, q in zip(x, m) if s <= a); e += (b - a) * f * (M - f)
    return F(1, 2) + e / (2 * n)
def problem(rng, n, J, L=6):
    """n groups, J visits: laws of A and B with the same mean at each visit, total mass 1"""
    out = []
    for _ in range(n):
        row = []
        for _ in range(J):
            x = rng.random(L); b = rng.dirichlet(np.ones(L) * .3); p = x @ b; h = rng.random(); y = p + (x - p) * h; row.append(((y, b), (x, b)) if rng.random() < .5 else ((x, b), (y, b)))
        out.append(row)
    return out
def form(P, side, T):
    n, J = len(P), len(P[0]); C = np.array([[[(P[g][j][side][1][:, None] * (P[g][j][side][0][:, None] <= T)).sum(0)] for j in range(J)] for g in range(n)])[:, :, 0]
    p = np.array([[P[g][j][side][0] @ P[g][j][side][1] for j in range(J)] for g in range(n)]); return C, p
if __name__ == '__main__':
    rnd = random.Random(0); done = 0
    while done < 200:
        V = [law(rnd) for _ in range(rnd.randint(1, 3))]; c = concordance(V)
        if c is not None: assert c == formula(V); done += 1
    print('200 random problems with up to 3 visits: the formula agrees with the count over pairs, exact')
    rng = np.random.default_rng(0); T = (np.arange(400) + .5) / 400; worst = 0
    for _ in range(60):
        J = int(rng.integers(1, 4)); n = 10; P = problem(rng, n, J); (CA, p), (CB, _) = form(P, 0, T), form(P, 1, T)
        def win(v): a, b, q = (np.tensordot(v, X, 1) for X in (CA, CB, p)); return ((b * (1 - b)).mean(1).sum() - (a * (1 - a)).mean(1).sum()) / (2 * (q * (1 - q)).sum()), min(q.min(), 1 - q.max())
        W = [rng.dirichlet(np.ones(n) * a) for a in (.1, .3, 1, 3) for _ in range(300)]; full = [(win(v), v) for v in W]; (t, rho), w = max(full, key=lambda z: z[0][0])
        for k in (2, 3, 4, 6):
            D = max(0, max(win(v * m / (v * m).sum())[0] for v in W[::4] for m in [np.isin(np.arange(n), np.argsort(-v)[:k])]), max(win(np.eye(n)[i])[0] for i in range(n)))
            worst = max(worst, (t - D) / (min(J * J / k ** 2, 1 / k) / (8 * rho * (1 - rho))))
    assert worst < 1; print(f'60 audits with 10 groups: largest hidden win {worst:.2f} of the bound')
    # a family with real gaps: at every visit B puts half of each group at x/2 and half at 1 - x/2, in a new random order of the groups; A as in the theorem on equal parts
    for J in (1, 2, 3):
        n = 8; x = (np.array([rng.permutation(n) for _ in range(J)]) + .5) / n; T = (np.arange(8 * n) + .5) / (8 * n)
        b = ((x[:, :, None] / 2 <= T) * .5 + (1 - x[:, :, None] / 2 <= T) * .5 - .5) / np.sqrt(8 * n); b = np.concatenate(list(b), 1) / np.sqrt(J); G = b @ b.T; u = np.full(n, 1 / n)
        N = u @ G @ u; a = np.sqrt(.125) + (G @ u - N) / np.sqrt(.125); K = 2 * (np.outer(a, a) - G); assert a.min() >= 0 and a.max() <= .5
        def top(S):
            v = np.zeros(n); v[list(S)] = 1 / len(S)
            for _ in range(300):
                for i, j in itertools.combinations(S, 2):
                    q = K[i, i] + K[j, j] - 2 * K[i, j]; l = (K[i] - K[j]) @ v; h = -l / q if q < 0 else np.sign(l); h = min(max(h, -v[i]), v[j]); v[i] += h; v[j] -= h
            return v @ K @ v
        t = u @ K @ u
        print(f'{J} visits:', ', '.join(f'k = {k}: gap {t - max(top(S) for S in itertools.combinations(range(n), k)):.5f}, bound {.5 * min(J * J / k ** 2, 1 / k):.3f}' for k in (2, 3, 4)))
        assert all(t - max(top(S) for S in itertools.combinations(range(n), k)) <= .5 * min(J * J / k ** 2, 1 / k) for k in (2, 3, 4))
    print('all hold')
