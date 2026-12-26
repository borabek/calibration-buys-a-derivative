"""Average precision when tied people are flagged together: order 1/k in both directions.
(1) a calibrated reversal of order 1/k; (2) matched blends of at most 8m+4 groups lose at most 48/(p m)."""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(11)

def j_tied(P, N):
    """p * AP, scores listed from high to low, precision taken at the end of every tie."""
    cp, c = np.cumsum(P), np.cumsum(P + N)
    return float(np.sum(P * np.divide(cp, c, out=np.zeros_like(c), where=c > 0)))

# definition against scikit-learn's convention, computed from its description
x = np.array([.9, .5, .2]); b = np.array([.2, .5, .3]); P, N = x * b, (1 - x) * b
rec = np.concatenate([[0], np.cumsum(P) / P.sum()]); pre = np.cumsum(P) / np.cumsum(b)
assert abs(np.sum(np.diff(rec) * pre) - j_tied(P, N) / P.sum()) < 1e-12

# (1) reversal
def gap(k, w):
    K = 512 * k; a = 1 / (32 * K); s = 1 / (256 * k)
    c = .5 - (8 * np.arange(K) + 4) * a
    def lay(h0, l0, h, l): return np.ravel(np.column_stack([np.r_[h0, h], np.r_[l0, l]]))
    xA, bA = lay(.75, .75 - s, c + a, c - a), lay(.5, 0, w / 4, w / 4)
    xB, bB = lay(.75 + s, .75 - s, c, c - a), lay(.25, .25, w / 2, 0 * w)
    assert (np.diff(xA) < 0).all() and (np.diff(xB) < 0).all()
    return j_tied(xB * bB, (1 - xB) * bB) - j_tied(xA * bA, (1 - xA) * bA)

for k in (1, 2, 4, 8, 16):
    K = 512 * k; full = gap(k, np.full(K, 1 / K)); worst = -np.inf
    for trial in range(300):
        w = np.zeros(K); S = rng.choice(K, k, replace=False) if trial else np.arange(k)
        w[S] = 1 / k if trial % 2 == 0 else rng.dirichlet(np.ones(k))
        worst = max(worst, gap(k, w))
    print(f"k={k}: k-group blends k*gap {k * worst:+.2e} (<= {-1 / 1024:+.2e}), all groups {k * full:+.2e} (>= {1 / 4096:+.2e})")
    assert worst <= -1 / (1024 * k) and full >= 1 / (4096 * k)

# (2) matching positives and negatives on depth cells, no calibration
for m in (2, 4, 8, 16):
    w_max, groups = 0, 0
    for _ in range(12):
        K, n = 160, 300
        PG, NG = np.zeros((K, n)), np.zeros((K, n))
        for i in range(K):
            q = rng.dirichlet(np.ones(6)); at = rng.choice(n, 6)
            np.add.at(PG[i], at[:3], q[:3]); np.add.at(NG[i], at[3:], q[3:])
        w = rng.dirichlet(np.ones(K)); P, N = w @ PG, w @ NG
        c = np.minimum(np.r_[0, np.cumsum(P + N)], 1); d = np.floor(m * np.sqrt(c) + 1e-12)
        key = (d[:-1] + d[1:]).astype(int)
        M = np.array([Q[:, key == e].sum(1) for e in np.unique(key) for Q in (PG, NG)])
        r = linprog(rng.normal(size=K), A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs-ds")
        assert r.success, r.message
        groups = max(groups, int((r.x > 1e-9).sum()))
        w_max = max(w_max, m * abs(j_tied(r.x @ PG, r.x @ NG) - j_tied(P, N)))
    print(f"m={m}: groups {groups} <= {4 * m + 2} (one score), m*|J gap| {w_max:.3f} <= 24")
    assert groups <= 4 * m + 2 and w_max <= 24
print("all checks passed")
