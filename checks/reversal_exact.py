"""Exact fractions: AUROC(B) - AUROC(A) = (1/k - sum w_i^2) / (256 k) on the 2k-group family, by direct counting of
positive-negative pairs. Also the gap 1/(64 k^2) of the version without the middle score."""
from fractions import Fraction as F
from random import Random
rng = Random(0)

def auroc(law):
    pos = [(x, x * m) for x, m in law.items()]; neg = [(x, (1 - x) * m) for x, m in law.items()]
    n = sum(p * q * (F(1) if x > z else F(1, 2) if x == z else 0) for x, p in pos for z, q in neg)
    return n / (sum(p for _, p in pos) * sum(q for _, q in neg))
def add(law, x, m): law[x] = law.get(x, F(0)) + m
def blends(k):
    n = 2 * k; yield [F(1, n)] * n
    for _ in range(12):
        w = [F(rng.randint(0, 9)) for _ in range(n)]; w[0] += 1; s = sum(w); yield [v / s for v in w]
    for _ in range(12):
        w = [F(0)] * n
        for i in rng.sample(range(n), k): w[i] = F(rng.randint(1, 9))
        s = sum(w); yield [v / s for v in w]
count = 0
for k in range(1, 7):
    n = 2 * k; a = F(1, 16 * k); s = a / (4 * k); a2 = F(1, 4 * n)
    for w in blends(k):
        A, B, A2, B2 = {}, {}, {}, {}
        for i, v in enumerate(w):
            x = (2 * i + 1) * a; add(A, x - a, v / 8); add(A, x + a, v / 8); add(B, x, v / 4); add(A, 1 - x, v / 4); add(B, 1 - x, v / 4)
            x = (2 * i + 1) * a2; add(A2, x - a2, v / 4); add(A2, x + a2, v / 4); add(B2, x, v / 2); add(A2, 1 - x, v / 2); add(B2, 1 - x, v / 2)
        add(A, F(1, 2), F(1, 2)); add(B, F(1, 2) - s, F(1, 4)); add(B, F(1, 2) + s, F(1, 4)); q = sum(v * v for v in w); d = auroc(B) - auroc(A)
        assert d == (F(1, k) - q) / (256 * k) and (sum(v > 0 for v in w) > k or d <= 0); assert auroc(B2) - auroc(A2) == -a2 / 4 * q; count += 1
print(f'{count} blends for k = 1..6: the formula holds exactly, and no blend of k groups shows a win')
