"""Checks of the identity for the hidden win (Theorem thm:quant), of the tilt (Lemma lem:tilt) and of the family that gives 1/6 (Theorem thm:sixth).
1. Tilt, in exact fractions: multiply the mass of positives by c in every group; scores stay calibrated after the same increasing map and no blend changes its AUROC difference.
2. Identity: at a maximiser w with value t, 2 p_v (1-p_v) (t - D(v)) = |b_v-b_w|^2 - |a_v-a_w|^2 - 2t (p_v-p_w)^2 for blends v on the support of w, at unequal rates.
3. Bounds 1/(2k^2) and 1/(3(k-1)^2) for every pattern of rates, on random problems by enumeration of supports.
4. Brownian family: B is the outcome rate x of the group, A is Brownian motion from x stopped at 0 and 1. k^2 times the gap, and the inequality |f|^2 - |Pf|^2 >= |f - Pf|^2 + tau |(Pf)'|^2."""
import itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize, nnls
rng = np.random.default_rng(5)
def law(L, G, exact=False, q=40):
    """masses of a calibrated score with values on a grid: (values, positives, negatives) by group"""
    val = sorted(rng.choice(np.arange(1, q), L, replace=False)); m = rng.integers(0, 6, (G, L)); m[m.sum(1) == 0, 0] = 1
    if exact: val = [F(int(v), q) for v in val]; m = [[F(int(x), int(r.sum())) for x in r] for r in m]; return val, [[x * v for x, v in zip(r, val)] for r in m], [[x * (1 - v) for x, v in zip(r, val)] for r in m]
    val = np.array(val) / q; m = m / m.sum(1, keepdims=True); return val, m * val, m * (1 - val)
def auc(P, N): return sum(p * (sum(N[:i]) + N[i] / 2) for i, p in enumerate(P)) / (sum(P) * sum(N))
def mix(w, M): return [sum(a * r[i] for a, r in zip(w, M)) for i in range(len(M[0]))]
def tilt():
    for _ in range(200):
        v, P, N = law(4, 4, True); c = F(int(rng.integers(1, 60)), int(rng.integers(1, 60))); w = [F(int(x)) for x in rng.integers(1, 9, 4)]; w = [x / sum(w) for x in w]; Z = [c * sum(p) + sum(n) for p, n in zip(P, N)]
        P2 = [[c * x / z for x in p] for p, z in zip(P, Z)]; N2 = [[x / z for x in n] for n, z in zip(N, Z)]; w2 = [a * z for a, z in zip(w, Z)]; w2 = [x / sum(w2) for x in w2]; m = [c * s / (1 - s + c * s) for s in v]
        assert all(p == s * (p + n) for r, t in zip(P2, N2) for p, n, s in zip(r, t, m)) and m == sorted(m) and auc(mix(w, P), mix(w, N)) == auc(mix(w2, P2), mix(w2, N2))
    print('tilt: 200 problems, exact')
def curve(val, P, N, s): F_ = np.array([[(P[g] + N[g])[val <= x].sum() for x in s] for g in range(len(P))]); return F_ - (1 - P.sum(1))[:, None]
def matrices(G, LA, LB):
    """two calibrated scores with the same rates: A is rebuilt so that its mean in every group equals that of B"""
    vb, Pb, Nb = law(LB, G); p = Pb.sum(1); va = np.array([0., .5, 1.]); a = rng.uniform(0, 1, G) * np.minimum(p, 1 - p); m = np.stack([1 - p - a, 2 * a, p - a], 1); return (va, m * va, m * (1 - va)), (vb, Pb, Nb), p
def delta_forms(A, B): U = lambda S: S[1] @ (np.tril(np.ones((len(S[0]),) * 2), -1) + np.eye(len(S[0])) / 2) @ S[2].T; return U(B) - U(A), np.outer(B[1].sum(1), B[2].sum(1))
def best(U, P, sup):
    """the largest value of v'Uv / v'Pv over the face; every stationary point is an eigenvector problem, solved by bisection on the value"""
    n = len(sup); u, p = (U + U.T)[np.ix_(sup, sup)], (P + P.T)[np.ix_(sup, sup)]; top = (-9, None)
    vals = np.linalg.eigvals(np.linalg.solve(p + 0, u)) if np.linalg.matrix_rank(p) == n else [t for t in np.roots(np.polyfit(np.linspace(-1, 1, n + 1), [np.linalg.det(u - t * p) for t in np.linspace(-1, 1, n + 1)], n))]
    for t in vals:
        if abs(np.imag(t)) > 1e-9: continue
        w, V = np.linalg.eigh(u - np.real(t) * p); v = V[:, np.argmin(abs(w))]; v = v / v.sum() if abs(v.sum()) > 1e-12 else v
        if (v > 1e-9).all():
            x = v @ u @ v / (v @ p @ v)
            if x > top[0]: top = (x, v)
    return top
def identity():
    done, worst, slack = 0, 0, [9, 9]; tries = 0
    while done < 300:
        tries += 1; G = 6; A, B, p = matrices(G, 3, 5); U, P = delta_forms(A, B); table = {s: best(U, P, list(s)) for k in range(1, G + 1) for s in itertools.combinations(range(G), k)}; s = max(table, key=lambda s: table[s][0]); t, x = table[s]
        for k in range(1, len(s)):
            gap = t - max(table[r][0] for r in table if len(r) <= k)
            if t >= -.5: slack[0] = min(slack[0], 1 / (2 * k * k) - gap); slack[1] = min(slack[1], 1 / (3 * (k - 1)**2) - gap) if k > 1 else slack[1]
        if len(s) < 2: continue
        done += 1; w = np.zeros(G); w[list(s)] = x; v = np.zeros(G); v[list(s)] = rng.dirichlet(np.ones(len(s))); e = np.arange(400) / 400 + 1 / 800; a, b = curve(*A, e), curve(*B, e); n2 = lambda f: (f**2).mean(); pv, pw = v @ p, w @ p
        worst = max(worst, abs(2 * pv * (1 - pv) * (t - v @ U @ v / (v @ P @ v)) - (n2((v - w) @ b) - n2((v - w) @ a) - 2 * t * (pv - pw)**2)))
    print(f'identity: 300 maximisers with two or more groups, largest error {worst:.1e}; smallest slack in the two bounds {slack[0]:.3f}, {slack[1]:.3f} ({tries} problems)'); assert worst < 1e-9 and min(slack) > 0
def brown(k, tau, th, M=3000, dense=400):
    """groups in [th, 1-th]; the best dense blend is a convex problem, solved exactly; the best k-blend is a local search from equal spacing"""
    n = np.arange(1, M + 1); r = np.sqrt(2 / (np.pi * n)**2 * (1 - np.exp(-(np.pi * n)**2 * tau))); R = lambda x: r[:, None] * np.sin(np.pi * np.outer(n, x)); g = th + (1 - 2 * th) * (np.arange(dense) + .5) / dense
    v = nnls(np.vstack([R(g), 1e3 * np.ones(dense)]), np.append(np.zeros(M), 1e3), maxiter=20000)[0]; v = (v + v[::-1]) / 2; v = v / v.sum(); full = -2 * ((R(g) @ v)**2).sum()
    def f(z): x = th + (1 - 2 * th) / (1 + np.exp(-z[:k])); e = np.exp(z[k:] - z[k:].max()); e = e / e.sum(); p = e @ x; return 1e4 * ((R(x) @ e)**2).sum() / (2 * p * (1 - p))
    y = (np.arange(k) + .5) / k; z = np.concatenate([np.log(y / (1 - y)), np.zeros(k)]); a = f(z); b = min(a, minimize(f, z, method='L-BFGS-B', options=dict(maxiter=60)).fun); x = np.sort(rng.uniform(th, 1 - th, k)); e = rng.dirichlet(np.ones(k)); s = (np.arange(20000) + .5) / 20000
    c = R(x) @ e; fv = (e[:, None] * ((s >= x[:, None]) - (1 - x)[:, None])).sum(0); m = np.arange(1, M + 1); co = -2 * np.sin(np.pi * np.outer(m[:600], x)) @ e / (np.pi * m[:600]) * np.exp(-(np.pi * m[:600])**2 * tau / 2); u = co @ np.cos(np.pi * np.outer(m[:600], s)); du = -(co * np.pi * m[:600]) @ np.sin(np.pi * np.outer(m[:600], s))
    assert (c**2).sum() >= ((fv - u)**2).mean() + tau * (du**2).mean() - 2e-4
    return k * k * (full + a / 1e4), k * k * (full + b / 1e4)
if __name__ == '__main__':
    tilt(); identity()
    for k in (6, 12, 24): tau = 1 / k**2; e, b = brown(k, tau, 1.5 * tau**.5); print(f'Brownian family, k={k}: k^2 times the gap to the best blend found {b:.4f}, to equal spacing {e:.4f} (limit at least 1/6 = 0.1667)', flush=True); assert b < 1 / 3
