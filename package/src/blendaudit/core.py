"""Comparison of risk scores by AUROC when the mix of groups changes.

A blend gives group i the weight v_i >= 0, with sum 1. The AUROC difference of B and A on a blend is v'Uv / v'Pv with P_ij = p_i (1 - p_j), made symmetric.
`near` works between limits for the weights, `everywhere` on all blends. Both return a blend that reaches a win and an upper bound that no blend exceeds."""
import numpy as np


def cross(score, y, g, K):
    """share of pairs, one person with the outcome from group i and one without from group j, in the right order; ties count one half"""
    level = np.unique(score, return_inverse=True)[1]; L = int(level.max()) + 1; n = np.bincount(g, minlength=K); pos, neg = np.zeros((K, L)), np.zeros((K, L))
    np.add.at(pos, (g[y == 1], level[y == 1]), 1); np.add.at(neg, (g[y == 0], level[y == 0]), 1)
    return pos @ (np.cumsum(neg, 1) - neg / 2).T / np.outer(n, n)


def pencil(XA, XB, p):
    P = np.outer(p, 1 - p); S = lambda M: (M + M.T) / 2
    return S(XB - XA), S(P)


def value(U, P, v): return float((v @ U @ v) / (v @ P @ v))


def pairs(U, P):
    """best blend of at most two groups, exact"""
    K = len(U); d = np.diag(U) / np.diag(P); a = int(d.argmax()); best, v = float(d[a]), np.eye(K)[a]
    if K == 1: return best, v
    i, j = np.triu_indices(K, 1); c = lambda M: (M[i, i], 2 * (M[i, j] - M[i, i]), M[i, i] + M[j, j] - 2 * M[i, j]); (u0, u1, u2), (q0, q1, q2) = c(U), c(P)
    A, B, C = u2 * q1 - u1 * q2, 2 * (u2 * q0 - u0 * q2), u1 * q0 - u0 * q1; root = np.sqrt(np.maximum(B * B - 4 * A * C, 0))
    for sign in (-1, 1):
        with np.errstate(all='ignore'): t = np.where(np.abs(A) > 1e-18, (-B + sign * root) / (2 * A), -C / B)
        t = np.where(np.isfinite(t), np.clip(t, 0, 1), 0); f = (u0 + u1 * t + u2 * t * t) / (q0 + q1 * t + q2 * t * t); m = int(f.argmax())
        if f[m] > best: best = float(f[m]); v = np.zeros(K); v[i[m]] = 1 - t[m]; v[j[m]] += t[m]
    return best, v


def fill(c, lo, hi):
    """a blend between the limits that maximises the linear function c"""
    v = lo.copy(); left = 1 - v.sum()
    for i in np.argsort(-c, kind='stable'): t = min(hi[i] - lo[i], left); v[i] += t; left -= t
    return v


def climb(M, v, lo, hi, steps=3000):
    """local ascent of v'Mv between the limits, two groups at a time"""
    v = v.copy(); g = M @ v
    for _ in range(steps):
        up, dn = np.where(v < hi - 1e-13, g, -np.inf), np.where(v > lo + 1e-13, g, np.inf); i, j = int(up.argmax()), int(dn.argmin()); gain = g[i] - g[j]
        if not gain > 1e-15: break
        q = M[i, i] + M[j, j] - 2 * M[i, j]; t = min(hi[i] - v[i], v[j] - lo[j]); t = t if q >= 0 else min(t, -gain / q); v[i] += t; v[j] -= t; g += t * (M[:, i] - M[:, j])
    return v


def improve(U, P, v, lo, hi):
    best = value(U, P, v)
    for _ in range(30):
        w = climb(U - best * P, v, lo, hi); b = value(U, P, w)
        if b <= best + 1e-13: break
        best, v = b, w
    return best, v


def ceiling(M, b, lo, hi):
    """upper bound on v'Mv between the limits: every square is replaced by its chord, with weights that make the rest concave, and a concave function lies below its tangent"""
    free = hi > lo + 1e-13; R = np.where(free, hi - lo, 0); f = np.flatnonzero(free)
    if len(f) < 2: return float(b @ M @ b)
    Q = np.eye(len(f)) - np.outer(R[f], R[f]) / (R[f] @ R[f]); lam = max(np.linalg.eigvalsh(Q @ (M[np.ix_(f, f)] * np.outer(R[f], R[f])) @ Q)[-1], 0) * (1 + 1e-9) + 1e-18
    d = np.zeros(len(b)); d[f] = lam / R[f] ** 2; N = M - np.diag(d); c = d * (lo + hi); v = b.copy(); g = 2 * N @ v + c
    for _ in range(20000):
        up, dn = np.where(v < hi - 1e-13, g, -np.inf), np.where(v > lo + 1e-13, g, np.inf); i, j = int(up.argmax()), int(dn.argmin()); gain = g[i] - g[j]
        if not gain > 1e-12: break
        q = N[i, i] + N[j, j] - 2 * N[i, j]; t = min(hi[i] - v[i], v[j] - lo[j], gain / max(-2 * q, 1e-300)); v[i] += t; v[j] -= t; g += 2 * t * (N[:, i] - N[:, j])
    return float(v @ N @ v + c @ v - (d * lo * hi).sum() + g @ (fill(g, lo, hi) - v))


def near(U, P, p, w, lo, hi, starts=60):
    """largest win of B between the limits: value, blend, upper bound. w is a blend between them"""
    r = np.random.default_rng(0); best, b = max((improve(U, P, v, lo, hi) for v in [w, *(fill(r.normal(size=len(w)), lo, hi) for _ in range(starts))]), key=lambda x: x[0])
    rates = [p @ fill(p, lo, hi), p @ fill(-p, lo, hi)]; least = min(x * (1 - x) for x in rates)
    return best, b, best + max(ceiling(U - best * P, b, lo, hi), 0) / least


def everywhere(U, P, tol=1e-4, iters=4000):
    """largest win of B on all blends: value, blend, upper bound. If N >= 0 and M + N - s 11' has no eigenvalue above e, then v'Mv <= s + max(e, 0)"""
    K = len(U); zero, one = np.zeros(K), np.ones(K); starts = [one / K, pairs(U, P)[1]] + [.9 * np.eye(K)[i] + .1 / K for i in range(K)]
    best, b = max((improve(U, P, v, zero, one) for v in starts), key=lambda x: x[0]); least = P.min(); up = np.inf
    for _ in range(5):
        M = U - best * P; size = np.abs(M).max() or 1.; A = M / size; E = np.ones((K, K)); X = E / K ** 2; N = np.zeros((K, K)); S = N.copy(); sig = 1.; bound = np.inf
        for it in range(1, iters + 1):
            s = ((A + S + N).sum() + (X.sum() - 1) / sig) / K ** 2; l, V = np.linalg.eigh(s * E - A - N - X / sig); S = (V * np.maximum(l, 0)) @ V.T
            new = np.maximum(s * E - A - S - X / sig, 0); dual = np.abs(new - N).max() * sig; N = new; R = A + S + N - s * E; X = X + sig * R
            if it % 25 == 0:
                for shift in (0., .5 * tol * least / size): bound = min(bound, s + shift + max(np.linalg.eigvalsh(A + N - (s + shift) * E)[-1], 0))
                if bound * size <= tol * least: break
                e = np.abs(R).max(); sig *= 1.5 if e > 3 * dual else (1 / 1.5 if dual > 3 * e else 1)
        up = min(up, best + max(bound * size, 0) / least); x = np.maximum(X.sum(0), 0); new, w = improve(U, P, x / x.sum(), zero, one) if x.sum() > 1e-9 else (best, b)
        if new <= best + 1e-9: break
        best, b = new, w
    return best, b, max(up, best)


def compare(y, group, scores, factor=1.5, limits=None, all_blends=True):
    """All ordered pairs of scores. y is 0 or 1, group holds labels, scores maps names to numbers where higher means more risk.
    Every group keeps its share of the file up to `factor`, or `limits` maps labels to (low, high)."""
    y = np.asarray(y); names, g = np.unique(np.asarray(group).astype(str), return_inverse=True); K = len(names); n, pos = np.bincount(g, minlength=K), np.bincount(g, y, K); w = n / n.sum(); p = pos / n
    if not np.isin(y, (0, 1)).all(): raise ValueError('the outcome must be 0 or 1')
    if (bad := names[(pos == 0) | (pos == n)]).size: raise ValueError('every group needs people with and without the outcome. Merge or leave out: ' + ', '.join(bad))
    if any(not np.isfinite(s).all() for s in scores.values()): raise ValueError('a score is not a number')
    if limits is None:
        if not factor >= 1: raise ValueError('the factor must be at least 1')
        lo, hi = w / factor, np.minimum(w * factor, 1)
    else:
        if set(limits) != set(names): raise ValueError('the limits must name every group once')
        lo, hi = np.array([limits[m] for m in names], dtype=float).T
        if (lo < 0).any() or (hi > 1).any() or (lo > hi).any() or lo.sum() > 1 + 1e-12 or hi.sum() < 1 - 1e-12: raise ValueError('no blend respects these limits')
    start = w if (w >= lo).all() and (w <= hi).all() else fill(w, lo, hi); X = {m: cross(np.asarray(s, float), y, g, K) for m, s in scores.items()}; auc = {m: float(w @ x @ w / (w @ p * (1 - w @ p))) for m, x in X.items()}; runs = []
    for A in scores:
        for B in scores:
            if A == B: continue
            U, P = pencil(X[A], X[B], p); b, v, u = near(U, P, p, start, lo, hi); r = dict(A=A, B=B, today=auc[B] - auc[A], groups_won=int((np.diag(U) > 0).sum()), near=b, near_blend=v, near_bound=u)
            if all_blends: e, x, t = everywhere(U, P); r.update(all=e, all_blend=x, all_bound=t, near_bound=min(u, t))
            runs.append(r)
    regret = {m: (max(0., *(r['near'] for r in runs if r['A'] == m)), max(0., *(r['near_bound'] for r in runs if r['A'] == m))) for m in scores} if len(scores) > 1 else {}
    return dict(groups=[str(m) for m in names], people=int(len(y)), share=w, rate=p, low=lo, high=hi, movement=float((hi - lo).sum()), auroc=auc, runs=runs, regret=regret)
