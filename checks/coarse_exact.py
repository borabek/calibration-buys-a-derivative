"""Exact audit numbers for coarse scores: signature of the pencil, worst-case construction, and a direct search.
Uncalibrated: LA + LB - 1, or LA + LB - 2 if both are even. Calibrated: LB."""
import itertools, sys
import numpy as np
from scipy.linalg import null_space
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)

def forms(LA, LB, cal):
    """symmetric U, P on x = (aB, bB, aA, bA) and a basis of the admissible space; Delta = 2 x'Ux / x'Px in AUROC"""
    if cal:
        sB = np.linspace(.2, .8, LB); sA = np.array([.1, .5, .9]); n = LB + 3; U = np.zeros((n, n)); d = lambda s: np.abs(s[:, None] - s[None]) / 2
        U[:LB, :LB] = d(sB); U[LB:, LB:] = -d(sA); p = np.r_[sB, 0 * sA]; W = np.r_[1 + 0 * sB, 0 * sA]; C = [np.r_[sB, -sA], np.r_[1 + 0 * sB, -1 - 0 * sA]]
    else:
        n = 2 * (LA + LB); U = np.zeros((n, n)); o = 0; ones = []
        for L, sg in ((LB, 1), (LA, -1)):
            S = np.sign(np.arange(L)[:, None] - np.arange(L)[None]); U[o:o+L, o+L:o+2*L] = sg * S / 2; U[o+L:o+2*L, o:o+L] = sg * S.T / 2; ones += [(o, L), (o + L, L)]; o += 2 * L
        v = [np.r_[np.zeros(i), np.ones(L), np.zeros(n - i - L)] for i, L in ones]; p, W = v[0], v[1]; C = [v[0] - v[2], v[1] - v[3]]
    P = np.outer(p, W - p); P = P + P.T; return U, P, null_space(np.array(C)), W
def best(U, P, X, k):
    """max of x'Ux/x'Px over blends of at most k rows of X, by the critical points of every face"""
    out = -np.inf
    for m in range(1, k + 1):
        for F in itertools.combinations(range(len(X)), m):
            Y = X[list(F)]; u, q = Y @ U @ Y.T, Y @ P @ Y.T
            if m == 1: out = max(out, u[0, 0] / q[0, 0]); continue
            l, V = np.linalg.eig(np.linalg.solve(q, u)) if np.linalg.cond(q) < 1e14 else np.linalg.eig(np.linalg.pinv(q) @ u)
            for v in V.T.real:
                v = v / v.sum() if abs(v.sum()) > 1e-9 else v
                if v.min() > -1e-7 and v @ q @ v > 1e-12: out = max(out, v @ u @ v / (v @ q @ v))
    return out
def point(LA, LB, cal):
    if cal:
        sB = np.linspace(.2, .8, LB); g = np.full(LB, 1 / LB); IB = g @ np.abs(sB[:, None] - sB[None]) @ g; f = lambda t: 2 * (2 * (t / 2) * (1 - t) * .4) + 2 * (t / 2)**2 * .8
        lo, hi = 0, 1
        for _ in range(80): mid = (lo + hi) / 2; lo, hi = (mid, hi) if f(mid) < IB else (lo, mid)
        return np.r_[g, lo / 2, 1 - lo, lo / 2]
    while True:
        x = []; p = rng.uniform(.35, .65)
        for L in (LB, LA): b = rng.dirichlet(4 * np.ones(L)); c = rng.dirichlet(4 * np.ones(L)); x += [p * b, p * b + (1 - p) * c]
        return np.concatenate(x)
def build(LA, LB, cal):
    U, P, B, W = forms(LA, LB, cal); r = LB if cal else LA + LB - (2 if LA % 2 == LB % 2 == 0 else 1); x = point(LA, LB, cal); t = 0 if cal else x @ U @ x / (x @ P @ x)
    Q = U - t * P; E = np.linalg.eigvalsh(B.T @ Q @ B); ind = int((E < -1e-9).sum()); y = Q @ x; y = B @ (B.T @ y); H = B @ null_space(np.array([(Q @ x) @ B, (Q @ y) @ B])); e, V = np.linalg.eigh(H.T @ Q @ H); N = H @ (V[:, e < -1e-9] / np.sqrt(-e[e < -1e-9]))
    assert ind == r == N.shape[1] + 1, (LA, LB, cal, ind, r, N.shape)
    if r == 1: return r, 1.
    G = np.eye(r) - 1 / r; u, s, _ = np.linalg.svd(G); D = (u[:, :r-1] * s[:r-1]) @ N.T; eta = .5 * min((x / np.maximum(-D, 1e-12)).min(), 1) if cal else .3 * min(1, x.min() / np.abs(D).max())
    if not cal:                                   # keep a < b in every group
        while any(((x + eta * d)[o:o+L] >= (x + eta * d)[o+L:o+2*L]).any() or (x + eta * d).min() <= 0 for d in D for o, L in ((0, LB), (2 * LB, LA))): eta /= 2
    X = x + eta * D; X /= (X @ W)[:, None]; return r, best(U, P, X, r) - best(U, P, X, r - 1)
bad = 0
for cal in (False, True):
    out = []
    for LA, LB in ([(3, b) for b in range(2, 8)] if cal else [(a, b) for a in range(1, 6) for b in range(a, 6) if a + b > 2]):
        r, gap = build(LA, LB, cal); bad += gap <= 1e-12; out.append(f'{LA},{LB}:{r}')
    print('calibrated' if cal else 'uncalibrated', 'LA,LB:audit number', ' '.join(out))
viol = need = 0
for _ in range(400):                              # upper bound on random problems, groups close to a worst-case point
    LA, LB = rng.integers(1, 4, 2)
    if LA + LB < 3: continue
    U, P, B, W = forms(LA, LB, False); r = LA + LB - (2 if LA % 2 == LB % 2 == 0 else 1); x = point(LA, LB, False); X = []
    while len(X) < r + 2:
        z = x + .15 * rng.uniform(0, 1) * B @ rng.normal(size=B.shape[1]) * x.min()**.5
        if z.min() > 0 and all((z[o:o+L] < z[o+L:o+2*L]).all() for o, L in ((0, LB), (2 * LB, LA))): X.append(z / (W @ z))
    X = np.array(X); full, at = best(U, P, X, r + 2), best(U, P, X, r); viol += full > at + 1e-9; need += full > best(U, P, X, max(1, r - 2)) + 1e-9
print(f'constructions without a strict gap: {bad}; random problems: {viol} violations of the upper bound, {need} needed more than r-2 groups')
