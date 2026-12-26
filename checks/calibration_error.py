"""AUROC when the scores have a calibration error eps, at a fixed outcome rate p.
(1) the identity with the error term; (2) blends of at most 4m-2 groups lose at most
1/(8p(1-p)m^2) + (eps_A+eps_B)/(p(1-p)m), and also at most 2/m for any scores; (3) an exact
reversal AUROC_B - AUROC_A = min(1, eps/(2p)) (1/k - sum w^2) / 2."""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(11)
def half(x, b, t):
    """Mass below t plus half of the mass at t."""
    return ((x[None, :] < t[:, None]) + .5 * (x[None, :] == t[:, None])) @ b
def auroc(x, P, N): return P @ half(x, N, x) / (P.sum() * N.sum())
def energy(x, b): return b @ np.abs(x[:, None] - x[None, :]) @ b

big = 0
for _ in range(300):
    n = 9; x = rng.integers(0, 12, n) / 11; q = rng.dirichlet(np.ones(2 * n)); P, N = q[:n], q[n:]; b, p = P + N, P.sum()
    rhs = .5 + (energy(x, b) / 2 + (P - x * b) @ (2 * half(x, b, x) - 1)) / (2 * p * (1 - p))
    big = max(big, abs(rhs - auroc(x, P, N)))
print(f"identity, largest error {big:.1e}"); assert big < 1e-12

def cuts(x, b, m):
    """Rows for the masses up to and below the quantiles j/m, and the fixed midpoint function."""
    o = np.argsort(x); Q = b.sum(); tau = np.array([x[o][np.searchsorted(np.cumsum(b[o]), j * Q / m - 1e-13)] for j in range(1, m)])
    le, lt = (x[None, :] <= tau[:, None]) * 1., (x[None, :] < tau[:, None]) * 1.
    c = lambda t: ((.5 + (tau[None, :] <= t[:, None]).sum(1)) + (.5 + (tau[None, :] < t[:, None]).sum(1))) / 2 * Q / m
    return np.vstack([le, lt]), c(x)

def problem(K, n, eps):
    x = np.sort(rng.random(n)); P, N = np.zeros((K, n)), np.zeros((K, n))
    for g in range(K):
        at = rng.choice(n, 5, replace=False); b = rng.dirichlet(np.ones(5)); r = np.clip(x[at] + eps * rng.choice([-1, 1], 5), 0, 1)
        P[g, at], N[g, at] = b * r, b * (1 - r)
    return x, P, N
for eps in (0, .05, .3, 1):
    for m in (2, 4, 8):
        w1 = w2 = band = grp = 0
        for _ in range(5):
            K = 150; xA, PA, NA = problem(K, 200, eps); xB = np.sort(rng.random(200)); at = np.stack([rng.choice(200, 5, replace=False) for _ in range(K)])
            # B sees the same outcomes: move the people of A to new values, keep rates by group
            PB, NB = np.zeros_like(PA), np.zeros_like(NA); pg = PA.sum(1)
            for g in range(K):
                h, l = rng.dirichlet(np.ones(5)), rng.dirichlet(np.ones(5)); PB[g, at[g]], NB[g, at[g]] = pg[g] * h, (1 - pg[g]) * l
            w = rng.dirichlet(np.ones(K)); p = w @ pg; pq = p * (1 - p)
            eA, eB = np.abs(PA - xA * (PA + NA)).sum(1).max(), np.abs(PB - xB * (PB + NB)).sum(1).max()
            win = lambda v: auroc(xB, v @ PB, v @ NB) - auroc(xA, v @ PA, v @ NA)
            # what the proofs neglect: the win minus its part that is linear in the blend, on random vertices
            RA, cA = cuts(xA, w @ NA, m); RB, cB = cuts(xB, w @ NB, m); lin = (PB @ cB - PA @ cA) / pq
            M = np.vstack([np.ones(K), pg, (NA @ RA.T).T, (NB @ RB.T).T]); r = linprog(rng.normal(size=K), A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs-ds")
            assert r.success; w1 = max(w1, abs((win(w) - lin @ w) - (win(r.x) - lin @ r.x)) * m / 2); grp = max(grp, (r.x > 1e-9).sum())
            # quantiles of all people: the error part and the band of the distribution function
            bA, bB = PA + NA, PB + NB; RA, cA = cuts(xA, w @ bA, m); RB, cB = cuts(xB, w @ bB, m)
            lin = (PB - xB * bB) @ (2 * cB - 1) - (PA - xA * bA) @ (2 * cA - 1)
            M = np.vstack([np.ones(K), pg, (bA @ RA.T).T, (bB @ RB.T).T]); r = linprog(rng.normal(size=K), A_eq=M, b_eq=M @ w, bounds=(0, None), method="highs-ds")
            assert r.success; v = r.x; grp = max(grp, (v > 1e-9).sum()); T = lambda x, P, b, u: ((u @ P) - x * (u @ b)) @ (2 * half(x, u @ b, x) - 1)
            rest = lambda u: T(xB, PB, bB, u) - T(xA, PA, bA, u) - lin @ u
            if eA + eB > 0: w2 = max(w2, abs(rest(w) - rest(v)) * m / (2 * (eA + eB)))
            band = max(band, 2 * m * np.abs(half(xB, v @ bB, xB) - cB).max())
        print(f"eps={eps}, m={m}: groups {grp} <= {4*m-2}, used / proved: any scores {w1:.3f}, error term {w2:.3f}, band {band:.3f}")
        assert grp <= 4 * m - 2 and max(w1, w2, band) <= 1 + 1e-9

big = 0
for k in (1, 2, 3, 8):
    for p in (.5, .1, .01, .9):
        for eps in (.001, .03, .4, 1):
            K = 2 * k; al, d = min(1, eps / (2 * p)), eps / 2; i = np.arange(K)
            xA = np.r_[1, d * 2 * i / (2 * K), d * (2 * i + 1) / (2 * K)]; xB = np.array([0., 1.]); eta = al * (1 - 1 / k)
            for t in range(6):
                w = np.full(K, 1 / K) if t == 0 else rng.dirichlet(np.ones(K))
                PA, NA = np.r_[p * (1 - al), 0 * w, p * al * w], np.r_[0, (1 - p) * w, 0 * w]
                PB, NB = np.array([p * eta, p * (1 - eta)]), np.array([1 - p, 0.])
                big = max(big, abs(auroc(xB, PB, NB) - auroc(xA, PA, NA) - al / 2 * (1 / k - w @ w)))
                assert np.abs(PA - xA * (PA + NA)).sum() <= eps + 1e-12 and np.abs(PB - xB * (PB + NB)).sum() <= eps + 1e-12
print(f"exact reversal, largest error {big:.1e}"); assert big < 1e-12
print("all checks passed")
