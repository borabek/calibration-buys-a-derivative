"""Average precision: (1) the gain-curve formula against a direct simulation with ties broken at
random; (2) matched blends of at most 12m+4 groups against the bounds 7/m^2 and 3/m^2."""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(5)

def gain(x, b, u):
    c = np.concatenate([[0], np.cumsum(b)])
    g = np.concatenate([[0], np.cumsum(x * b)])
    return np.interp(u, c, g)

def ap_num(x, b):
    """p*AP by exact integration: within a value the precision is x + const/u."""
    c = np.concatenate([[0], np.cumsum(b)]); g = np.concatenate([[0], np.cumsum(x * b)])
    out = 0.0
    for k in range(len(x)):
        if b[k] <= 0: continue
        r = g[k] - x[k] * c[k]
        out += x[k] * (x[k] * b[k] + (r * np.log(c[k + 1] / c[k]) if c[k] > 0 else 0.0))
    return out

# (1) direct simulation
x = np.array([.9, .7, .4, .35, .1]); b = np.array([.1, .25, .3, .15, .2]); p = x @ b
N, vals = 400_000, []
for _ in range(20):
    s = rng.choice(5, N, p=b); y = rng.random(N) < x[s]
    o = np.lexsort((rng.random(N), s)); y = y[o]
    vals.append((np.cumsum(y) / np.arange(1, N + 1))[y].mean())
se = np.std(vals, ddof=1) / np.sqrt(20)
print(f"formula {ap_num(x, b) / p:.6f}  simulation {np.mean(vals):.6f} +- {se:.6f}")
assert abs(ap_num(x, b) / p - np.mean(vals)) < 4 * se

# (2) matched blends
def cells(x, b, m):
    c = np.concatenate([[0], np.cumsum(b)])
    d = np.floor(m * np.sqrt(np.minimum(c, 1)) + 1e-12)
    return (d[:-1] + d[1:] + m - np.floor(m * x)).astype(int)

for m in (2, 4, 8):
    worst_j = worst_g = 0; most = 0
    for _ in range(12):
        K, n = 160, 300
        x = np.sort(rng.random(n))[::-1]
        laws = np.zeros((K, n))
        for i in range(K):
            at = rng.choice(n, 3, replace=False)
            laws[i, at] = rng.dirichlet(np.ones(3))
        w = rng.dirichlet(np.ones(K)); bw = w @ laws; key = cells(x, bw, m)
        rows = []
        for c in np.unique(key):
            rows.append(laws[:, key == c].sum(1))
            if (key == c).sum() > 1:  # for a single value the moment follows from the mass
                rows.append(laws[:, key == c] @ (m * (x[key == c] - x[key == c][-1])))
        M = np.array(rows)
        r = linprog(rng.normal(size=K), A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs-ds")
        assert r.success
        v = r.x; most = max(most, int((v > 1e-9).sum())); bv = v @ laws
        u = np.linspace(0, 1, 4001)
        worst_j = max(worst_j, abs(ap_num(x, bv) - ap_num(x, bw)) * m * m)
        worst_g = max(worst_g, np.abs(gain(x, bv, u) - gain(x, bw, u)).max() * m * m)
    print(f"m={m}: groups <= {most} (one score: bound {6 * m + 2}), "
          f"m^2*|J gap| {worst_j:.3f} <= 7, m^2*|gain gap| {worst_g:.3f} <= 3")
    assert worst_j <= 7 and worst_g <= 3 and most <= 6 * m + 2
print("all checks passed")
