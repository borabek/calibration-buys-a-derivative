"""AUROC bounds without a factor 1/p. Levels sin^2(pi j/(2m)), s = sin(pi/(2m)), one equation per level.
(1) on the cell [c, d] between two levels (y-c)(d-y) <= s^2 y(1-y); (2) calibrated scores: a blend of at most m+1 groups
loses at most s^2 (2 AUROC_B(w) - 1)/2; (3) calibration errors: a blend of at most 2m groups loses at most
s^2/2 (1 + eps_B/(p(1-p))) + s (eps_A+eps_B)/(p(1-p)); (4) scaling a calibrated score by 2p moves the rate from 1/2 to p
and multiplies 2 AUROC - 1 by 1/(2(1-p)). The blend is found by one linear program, along the gradient of the convex
function of the proof."""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(12)
def half(x, b, t): return ((x[None, :] < t[:, None]) + .5 * (x[None, :] == t[:, None])) @ b
def auroc(x, P, N): return P @ half(x, N, x) / (P.sum() * N.sum())
lvl = lambda i, m: (1 - np.cos(np.pi * np.asarray(i) / m)) / 2

low = 1
for m in range(1, 60):
    s = np.sin(np.pi / (2 * m))
    for i in range(m):
        c, d = lvl(i, m), lvl(i + 1, m); y = np.linspace(c, d, 101); low = min(low, (s * s * y * (1 - y) - (y - c) * (d - y)).min())
        assert d - c <= s + 1e-12
print(f"cell inequality: smallest slack {low:.1e}"); assert low > -1e-12

def cuts(x, b, m):
    """One row per level (a share th of the people at the cut itself), and the cuts."""
    o = np.argsort(x); cum = np.cumsum(b[o]); rows, tau = [], []
    for j in range(1, m):
        q = lvl(j, m); t = x[o][min(np.searchsorted(cum, q - 1e-14), len(x) - 1)]
        l, u = b[x < t].sum(), b[x <= t].sum(); th = np.clip((q - l) / (u - l), 0, 1); rows.append((1 - th) * (x < t) + th * (x <= t)); tau.append(t)
    return np.array(rows).reshape(m - 1, len(x)), np.array(tau)
def mid(x, t, m):
    a, b = (t[:, None] <= x).sum(0), (t[:, None] < x).sum(0); return (lvl(a, m) + lvl(a + 1, m) + lvl(b, m) + lvl(b + 1, m)) / 2
def problem(K, n, p, eps):
    """Groups with rate about p; most scores lie near p, a few are high."""
    x = np.sort(np.r_[rng.random(n // 2) * min(1, 4 * p), rng.random(n - n // 2)]); P, N = np.zeros((K, n)), np.zeros((K, n))
    for g in range(K):
        at = rng.choice(n, 6, replace=False); b = rng.dirichlet(np.ones(6)) * np.where(x[at] > 4 * p, p, 1); b /= b.sum()
        r = np.clip(x[at] + eps * rng.choice([-1, 1], 6), 0, 1); P[g, at], N[g, at] = b * r, b * (1 - r)
    return x, P, N
def equal(P, N, s):
    """Lower the rate of each group to s by adding people with value 0 and no outcome."""
    f = s / P.sum(1); return np.c_[P * f[:, None], 0 * f], np.c_[N * f[:, None], 1 - f]
K, n = 150, 200
for p0 in (.5, .05, .002):
    for e0 in (0, .3 * p0):
        for m in (2, 4, 8):
            s = np.sin(np.pi / (2 * m)); worst = -np.inf; used = grp = steps = 0
            for _ in range(5):
                xA, PA, NA = problem(K, n, p0, e0); xB, PB, NB = problem(K, n, p0, e0); r = np.minimum(PA.sum(1), PB.sum(1))
                PA, NA = equal(PA, NA, r); PB, NB = equal(PB, NB, r); xA, xB = np.r_[xA, 0], np.r_[xB, 0]; bA, bB = PA + NA, PB + NB
                w = rng.dirichlet(np.ones(K)); p = w @ r; pq = p * (1 - p)
                eA, eB = np.abs(PA - xA * bA).sum(1).max(), np.abs(PB - xB * bB).sum(1).max()
                RA, tA = cuts(xA, w @ bA, m); RB, tB = cuts(xB, w @ bB, m)
                g = np.unique(np.r_[0, xA, xB, 1]); dt = np.diff(g); g = g[:-1]
                FA, FB = bA @ (xA[:, None] <= g), bB @ (xB[:, None] <= g); i = (tB[:, None] <= g).sum(0); c, d = lvl(i, m), lvl(i + 1, m)
                grad = (FB * (1 - c - d) - FA + 2 * FA * (w @ FA)) @ dt; M = [np.ones((1, K)), r[None], RB @ bB.T]
                if e0: M.append(RA @ bA.T); grad = grad + (PB - xB * bB) @ (mid(xB, tB, m) - 1) - (PA - xA * bA) @ (mid(xA, tA, m) - 1)
                M = np.vstack(M); M = M / np.abs(M).max(1, keepdims=True)
                lp = linprog(-grad, A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs-ds"); assert lp.success; v = lp.x; grp = max(grp, (v > 1e-10).sum())
                y = w @ FB; energy = dt @ (y * (1 - y)); q = dt @ ((y - c) * (d - y)); z = v @ FB; assert ((z - c) * (d - z)).min() > -1e-7
                win = lambda u: auroc(xB, u @ PB, u @ NB) - auroc(xA, u @ PA, u @ NA)
                bound = s * s / 2 * (2 * auroc(xB, w @ PB, w @ NB) - 1) if not e0 else s * s / 2 * (1 + eB / pq) + s * (eA + eB) / pq
                loss = win(w) - win(v); assert loss <= bound + 1e-7; worst = max(worst, loss / bound); used = max(used, q / (s * s * energy)); steps = max(steps, 1 / (8 * pq * m * m))
            top = 2 * m if e0 else m + 1
            print(f"rate {p0}, error {e0:.4f}, m={m}: groups {grp} <= {top}, energy used/proved {used:.3f}, largest loss/bound {worst:+.3f}; bound {s*s/2:.4f} for calibrated scores, with equal steps {steps:.3f}")
            assert grp <= top and used <= 1 + 1e-9

# a family on which B wins and every sparse blend loses: value x or {0, 1} for B, values 0, 1/2, 1 for A, then scaled by 2p
K = 80; X = (np.arange(K) + .5) / K; Mx = np.maximum(X, 1 - X); q = 1 / (2 * Mx); a = 2 / 9 + np.minimum(X, 1 - X) / 2; w = Mx / Mx.sum()
xB = np.r_[X, 0, 1]; one = .5 - q * X; bB = np.c_[np.diag(q), 1 - q - one, one]; xA = np.array([0, .5, 1]); bA = np.c_[.5 - a, 2 * a, .5 - a]
for p in (.5, .05, .002):
    yA, yB = 2 * p * xA, 2 * p * xB; win = lambda u: auroc(yB, (u @ bB) * yB, (u @ bB) * (1 - yB)) - auroc(yA, (u @ bA) * yA, (u @ bA) * (1 - yA)); out = []
    for m in (2, 4, 8, 16):
        s = np.sin(np.pi / (2 * m)); RB, tB = cuts(yB, w @ bB, m); g = np.unique(np.r_[0, yA, yB, 1]); dt = np.diff(g); g = g[:-1]
        FA, FB = bA @ (yA[:, None] <= g), bB @ (yB[:, None] <= g); i = (tB[:, None] <= g).sum(0); c, d = lvl(i, m), lvl(i + 1, m)
        grad = (FB * (1 - c - d) - FA + 2 * FA * (w @ FA)) @ dt; M = np.vstack([np.ones((1, K)), RB @ bB.T])
        lp = linprog(-grad / np.abs(grad).max(), A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs-ds"); assert lp.success; v = lp.x
        loss = win(w) - win(v); bound = s * s / 2 * (2 * auroc(yB, (w @ bB) * yB, (w @ bB) * (1 - yB)) - 1)
        assert (v > 1e-10).sum() <= m + 1 and 0 < loss <= bound + 1e-9; out.append(f"{loss / bound:.3f}")
    print(f"hard family, rate {p}: win {win(w):.4f}, loss/bound for m=2,4,8,16: {', '.join(out)}")

big = 0
for _ in range(300):
    n = 8; x = rng.random(n); b = rng.dirichlet(np.ones(n)); mu = b @ x; p = rng.random() * .5
    y = 2 * p * x; q = b @ y; f = 2 * p * mu * (1 - mu) / (q * (1 - q))
    big = max(big, abs((2 * auroc(y, b * y, b * (1 - y)) - 1) - f * (2 * auroc(x, b * x, b * (1 - x)) - 1)))
print(f"scaling identity, largest error {big:.1e}"); assert big < 1e-10
print("all checks passed")
