"""The family with Q_3 > V_3 (Proposition mixed), L copies of it side by side, against audits of 3L groups.
Every audit found gives an upper bound for the squared distance that must remain. If 12 k^2 times it stayed above 1 for many copies, the constant would be above 1/6. It does not."""
import numpy as np
from concurrent.futures import ProcessPoolExecutor
gaps = np.array([24, 143, 88, 82, 69, 69, 63, 62, 59, 140, 201]) / 1000; place = np.r_[0, np.cumsum(gaps)]
laws = [[(0, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(2, .29), (10, .71)], [(8, 1)], [(9, 1)], [(11, 1)]]; weight = np.array([188, 24, 214, 21, 33, 27, 82, 27, 202, 181]) / 999

def run(L):
    rng = np.random.default_rng(1); G0 = [[((place[a] + c) / L, m) for a, m in g] for c in range(L) for g in laws]; w = np.tile(weight, L) / L; w /= w.sum(); n = len(w); k = 3 * L
    cut = np.unique(np.round([x for g in G0 for x, _ in g] + [0, 1], 12)); F = np.array([[sum(m for x, m in g if x <= t + 1e-11) for t in cut[:-1]] for g in G0]) * np.sqrt(np.diff(cut)); y = w @ F; G = F @ F.T; b = F @ y
    def fit(S):
        S = list(S)
        while True:
            X = np.linalg.solve(G[np.ix_(S, S)] + 1e-13 * np.eye(len(S)), np.c_[b[S], np.ones(len(S))]); v = X[:, 0] + (1 - X[:, 0].sum()) / X[:, 1].sum() * X[:, 1]
            if v.min() >= -1e-12: return S, v
            S = [x for x, t in zip(S, v) if t > v.min()]
    def cost(S): S, v = fit(S); v = np.maximum(v, 0); v /= v.sum(); return ((v @ F[S] - y) ** 2).sum(), S
    best = 9
    for _ in range(6 if L < 5 else 2):
        f, S = cost(sorted({min(n - 1, int(x)) for x in np.searchsorted(np.cumsum(w), (np.arange(k) + rng.random()) / k)})); moved = True
        while moved:
            moved = False
            for out in ([None] if len(S) < k else []) + list(rng.permutation(S)):
                R = [x for x in S if x != out]; m = min((cost(sorted(R + [g])) for g in range(n) if g not in R and (out is None or abs(g - out) <= 12)), key=lambda t: t[0])
                if m[0] < f - 1e-12: f, S = m; moved = True; break
        best = min(best, f)
    return L, 12 * k * k * best

if __name__ == '__main__':
    with ProcessPoolExecutor(4) as ex: out = dict(ex.map(run, (1, 2, 3, 5)))
    for L, x in out.items(): print(f"{L} copies, {3 * L} of {10 * L} groups: 12 k^2 times the squared distance is at most {x:.3f}")
    assert out[1] > 1.64 and all(out[L] < 1 for L in out if L > 1); print("ok: the excess of k=3 is gone with two copies")
