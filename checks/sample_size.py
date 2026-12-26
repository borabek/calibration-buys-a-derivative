"""People per group that certify every blend at once.
Upper bound: with probability 1 - delta, |D^(w) - D(w)| <= 3/(p_w(1-p_w)) sqrt(log(4K^2/delta)/n) on all blends. The proof controls K^2
two-group averages, with mean u_gh for g != h and (1-1/n) u_gg on the diagonal. Lower bound: below log K/(512 eta^2) people no test works."""
from fractions import Fraction as F
from itertools import product
import numpy as np
rng = np.random.default_rng(11)

def kernel(a, b):
    "credit of B minus credit of A for a positive with scores a[i], b[i] against a negative with a[j], b[j]"
    c = lambda x: (x[:, None] > x[None, :]) + .5 * (x[:, None] == x[None, :]); return c(b) - c(a)
# 1. exact means, by enumeration of all samples: one group with 3 kinds of people and n = 3; two groups with n = 2
kinds = [(0, 1, 1), (1, 0, 0), (1, 1, 0)]  # score A, score B, outcome
def kap(u, v): 
    if not (u[2] and not v[2]): return F(0)
    c = lambda x, y: F(1) if x > y else F(1, 2) if x == y else F(0)
    return c(u[1], v[1]) - c(u[0], v[0])
p, q = [F(1, 2), F(1, 3), F(1, 6)], [F(1, 5), F(1, 5), F(3, 5)]; n = 3; m = F(0)
for x in product(range(3), repeat=n): m += p[x[0]] * p[x[1]] * p[x[2]] * sum(kap(kinds[i], kinds[j]) for i in x for j in x) / n ** 2
assert m == F(n - 1, n) * sum(p[i] * p[j] * kap(kinds[i], kinds[j]) for i in range(3) for j in range(3)); n = 2; m = F(0)
for x in product(range(3), repeat=4): m += p[x[0]] * p[x[1]] * q[x[2]] * q[x[3]] * sum(kap(kinds[i], kinds[j]) for i in x[:2] for j in x[2:]) / n ** 2
assert m == sum(p[i] * q[j] * kap(kinds[i], kinds[j]) for i in range(3) for j in range(3)); print("means of the two-group averages exact")

# 2. the bound on many blends at once
worst = 0; delta = .1; ent = 0
for trial in range(300):
    K, n, Z = int(rng.integers(1, 13)), int(rng.choice([5, 20, 100, 500])), int(rng.choice([2, 5, 40]))
    a, b = rng.integers(0, max(2, Z // 2), Z) / Z, rng.integers(0, max(2, Z // 2), Z) / Z; C = kernel(a, b); L = np.log(4 * K * K / delta)
    law = np.stack([rng.dirichlet(np.full(2 * Z, rng.choice([.1, 1, 5]))) for _ in range(K)]); emp = np.stack([rng.multinomial(n, l) for l in law]) / n
    f = lambda t: (t[:, :Z] @ C @ t[:, Z:].T, t[:, :Z].sum(1)); (U, r), (V, s) = f(law), f(emp); ent = max(ent, np.abs(U - V).max() / (2 * np.sqrt(L / n) + 1 / (4 * n)))
    w = np.concatenate([np.eye(K), rng.dirichlet(np.ones(K), 300), rng.dirichlet(np.full(K, .1), 300)])
    P, Q = w @ r, w @ s; D, E = P * (1 - P), Q * (1 - Q); ok = D > 1e-9; hat = np.where(E > 1e-12, np.einsum("ti,ij,tj->t", w, V, w) / np.where(E > 1e-12, E, 1), 0)
    dev = np.abs(hat - np.einsum("ti,ij,tj->t", w, U, w) / np.where(ok, D, 1)) * D / (3 * np.sqrt(L / n)); worst = max(worst, dev[ok].max())
print(f"300 random problems: largest deviation {worst:.3f} of the bound, largest average {ent:.3f} of its bound"); assert worst <= 1 and ent <= 1

# 3. lower bound: B has values 1/4, 1/2, 3/4 with masses r, 1-2r, r; r = 1/4, or 1/4 + 4 eta in one unknown group
auc = lambda r: F(1, 2) + r - r * r
def direct(r):
    x, m = [F(1, 4), F(1, 2), F(3, 4)], [r, 1 - 2 * r, r]
    return 4 * sum(x[i] * m[i] * (1 - x[j]) * m[j] * (F(1) if i > j else F(1, 2) if i == j else 0) for i in range(3) for j in range(3))
for e in (F(1, 32), F(1, 50), F(1, 300)):
    r = F(1, 4) + 4 * e; assert direct(r) == auc(r) and auc(r) - auc(F(1, 4)) == 2 * e - 16 * e * e >= e
    assert 2 * F(1, 4) * (1 + 16 * e) ** 2 + F(1, 2) * (1 - 16 * e) ** 2 == 1 + 256 * e * e and F(1, 4) * (1 + 16 * e) == r
for K, e in ((16, 1 / 32), (256, 1 / 64), (4096, 1 / 64)):
    n = int(np.log(K) / (512 * e * e)); R = 40000 if K < 300 else 4000; x = rng.binomial(n, .5, (R, K)); lr = np.exp(x * np.log1p(16 * e) + (n - x) * np.log1p(-16 * e)).mean(1)
    err = 1 - .5 * np.abs(lr - 1).mean(); low = 1 - .5 * K ** -.25; print(f"K={K}, eta=1/{round(1/e)}, n={n}: best test has total error {err:.3f} >= {low:.3f}"); assert err >= low - .01
print("all checks passed")
