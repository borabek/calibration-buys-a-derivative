"""Exact audits of an AUROC difference over blends of finite groups.

For finite groups the difference on a blend w is  Delta(w) = w'Uw / (p_w (1 - p_w)),  where U collects
the cross-group positive-negative comparisons. No calibration or equal-prevalence assumption is used.
Delta(w) <= t for every blend  <=>  w'(U - t P)w <= 0 on the simplex,  P_ij = p_i (1 - p_j).
Upper bounds are certified by a doubly nonnegative relaxation, with branch and bound as a second method.
"""
import heapq, time
import numpy as np
from scipy.optimize import linprog

def cross_matrix(codes, y, group, K):
    """X[i,j] = share of positive-negative pairs (positive from i, negative from j) ranked correctly, ties 1/2,
    scaled by p_i (1 - p_j). `codes` are integer ranks of the scores."""
    L = int(codes.max()) + 1; n = np.bincount(group, minlength=K)
    pos = np.zeros((K, L)); neg = np.zeros((K, L))
    np.add.at(pos, (group[y == 1], codes[y == 1]), 1); np.add.at(neg, (group[y == 0], codes[y == 0]), 1)
    below = np.cumsum(neg, 1) - neg / 2
    return (pos @ below.T) / np.outer(n, n)

def pencil(XA, XB, p):
    P = np.outer(p, 1 - p); S = lambda M: (M + M.T) / 2
    return S(XB - XA), S(P)

def value(U, P, w):
    return (w @ U @ w) / (w @ P @ w)

def pairs(U, P):
    """best blend of at most two groups, exactly"""
    K = len(U); best, bw = -9.0, None; i, j = np.triu_indices(K, 1); d = np.diag(U) / np.diag(P); a = int(d.argmax())
    best, bw = d[a], np.eye(K)[a]
    # f(t) = (u0 + u1 t + u2 t^2)/(q0 + q1 t + q2 t^2), t = weight of j
    c = lambda M: (M[i, i], 2 * (M[i, j] - M[i, i]), M[i, i] + M[j, j] - 2 * M[i, j])
    u0, u1, u2 = c(U); q0, q1, q2 = c(P)
    A, B, C = u2 * q1 - u1 * q2, 2 * (u2 * q0 - u0 * q2), u1 * q0 - u0 * q1
    disc = np.sqrt(np.maximum(B * B - 4 * A * C, 0))
    for sg in (-1, 1):
        with np.errstate(all='ignore'):
            t = np.where(np.abs(A) > 1e-18, (-B + sg * disc) / (2 * A), -C / B)
        t = np.where(np.isfinite(t), np.clip(t, 0, 1), 0); f = (u0 + u1 * t + u2 * t * t) / (q0 + q1 * t + q2 * t * t)
        m = int(f.argmax())
        if f[m] > best: best = f[m]; bw = np.zeros(K); bw[i[m]] = 1 - t[m]; bw[j[m]] += t[m]
    return float(best), bw

def ascend(M, w, steps=400):
    """local ascent of w'Mw on the simplex with pairwise exact steps"""
    w = w.copy(); g = M @ w
    for _ in range(steps):
        i = int(g.argmax()); s = np.flatnonzero(w > 1e-12); j = int(s[g[s].argmin()]); gain = g[i] - g[j]
        if gain < 1e-14: break
        q = M[i, i] + M[j, j] - 2 * M[i, j]; t = w[j] if q >= 0 else min(w[j], -gain / q)
        w[i] += t; w[j] -= t; g += t * (M[:, i] - M[:, j])
        if w[j] < 1e-12: w[j] = 0
    return w

def improve(U, P, w):
    """Dinkelbach steps: ascend U - tP at the current value t"""
    best = value(U, P, w)
    for _ in range(30):
        v = ascend(U - best * P, w); b = value(U, P, v)
        if b <= best + 1e-13: break
        best, w = b, v
    return best, w

def search(U, P):
    K = len(U); starts = [np.full(K, 1 / K), pairs(U, P)[1]] + [0.9 * np.eye(K)[i] + 0.1 / K for i in range(K)]
    return max((improve(U, P, w) for w in starts), key=lambda r: r[0])

def certify(U, P, t, w0, tol, limit=20):
    """Upper bound on max w'(U - tP)w by branch and bound. After centring, large positive eigenvectors are branched on,
    the small ones are replaced by their chord sum_i w_i R_ii, and negative ones enter through cutting planes.
    Returns (upper bound, better blend or None, nodes)."""
    M = U - t * P; K = len(M); M = (M + M.T) / 2; u = np.full(K, 1 / K); C = np.eye(K) - 1 / K; start = time.time()
    ev, V = np.linalg.eigh(C @ M @ C); ev, V = ev[::-1], V[:, ::-1]; pos = np.maximum(ev, 0)
    d = next(r for r in range(K + 1) if ((V[:, r:]**2) @ pos[r:]).max() <= tol / 2); lam, Z = pos[:d], V[:, :d]
    lin = 2 * M @ u + (V[:, d:]**2) @ pos[d:]; const0 = -u @ M @ u; N = V * np.sqrt(np.maximum(-ev, 0))
    cuts = [2 * N @ N[i] - N[i] @ N[i] for i in range(K)] + [2 * N @ (w0 @ N) - (w0 @ N) @ (w0 @ N)]; found = [None]
    def bound(lo, hi):
        lo, hi = lo - 1e-9, hi + 1e-9; obj = np.append(-(lin + Z @ (lam * (lo + hi))), 1.0); const = const0 - (lam * lo * hi).sum(); last = np.inf
        for _ in range(60):
            Q = np.array(cuts); A = np.block([[Q, -np.ones((len(Q), 1))], [Z.T, np.zeros((d, 1))], [-Z.T, np.zeros((d, 1))]])
            r = linprog(1e3 * obj, A, np.r_[np.zeros(len(Q)), hi, -lo], np.append(np.ones(K), 0)[None], [1], bounds=[(0, None)] * (K + 1), method='highs')
            if r.status == 2: return -np.inf, None
            if r.status != 0: return np.inf, w0
            ub = -r.fun / 1e3 + const; w = np.maximum(r.x[:K], 0); w /= w.sum(); x = w @ N
            if w @ M @ w > tol and found[0] is None: found[0] = w
            if ub <= tol or last - ub < tol / 50 or x @ x - r.x[K] < tol / 40: break
            cuts.append(2 * N @ x - x @ x); last = ub
        return ub, w
    lo, hi = Z.min(0), Z.max(0); ub, w = bound(lo, hi); H = [(-ub, 0, lo, hi, w)]; n = 1
    while H and d and -H[0][0] > tol and found[0] is None and time.time() - start < limit:
        _, _, lo, hi, w = heapq.heappop(H); z = w @ Z; j = int((lam * (hi - z) * (z - lo)).argmax())
        m = z[j] if min(z[j] - lo[j], hi[j] - z[j]) > .15 * (hi[j] - lo[j]) else (lo[j] + hi[j]) / 2
        for side in (0, 1):
            l2, h2 = lo.copy(), hi.copy(); (h2 if side == 0 else l2)[j] = m; b, v = bound(l2, h2); n += 1
            if b > tol: heapq.heappush(H, (-b, n, l2, h2, v))
    return (max(tol, -H[0][0]) if H else tol), found[0], n

def conic(M, tol, iters=4000):
    """Upper bound on max w'Mw over the simplex. If N >= 0 entrywise and M + N - s 11' has largest eigenvalue e, then
    w'Mw <= w'(M + N)w <= s + max(e, 0). The multipliers N, s come from ADMM; the bound is valid wherever it stops."""
    K = len(M); scale = np.abs(M).max(); A = M / scale; E = np.ones((K, K)); X = E / K**2; N = np.zeros((K, K)); S = np.zeros((K, K)); sig = 1.0; best = np.inf
    for it in range(1, iters + 1):
        s = ((A + S + N).sum() + (X.sum() - 1) / sig) / K**2
        l, V = np.linalg.eigh(s * E - A - N - X / sig); S = (V * np.maximum(l, 0)) @ V.T
        Nn = np.maximum(s * E - A - S - X / sig, 0); dual = np.abs(Nn - N).max() * sig; N = Nn; R = A + S + N - s * E; X = X + sig * R
        if it % 25 == 0:
            for shift in (0.0, 0.5 * tol / scale):
                ub = s + shift + max(np.linalg.eigvalsh(A + N - (s + shift) * E)[-1], 0); best = min(best, ub)
            if best * scale <= tol: break
            p = np.abs(R).max(); sig *= 1.5 if p > 3 * dual else (1 / 1.5 if dual > 3 * p else 1)
    w = np.maximum(X.sum(0), 0); return best * scale, w / w.sum() if w.sum() > 1e-9 else np.full(K, 1 / K), it

def audit(U, P, eta=1e-4, limit=0):
    """global maximum of Delta with a certified upper bound; `limit` seconds of branch and bound if the conic bound is not enough"""
    best, w = search(U, P); pmin = P.min(); steps = 0
    for _ in range(5):
        M = U - best * P; ub, x, n = conic((M + M.T) / 2, eta * pmin); steps += n; b2, w2 = improve(U, P, x)
        if b2 <= best + 1e-9: break
        best, w = b2, w2
    if ub > eta * pmin and limit: ub = min(ub, certify(U, P, best, w, eta * pmin, limit)[0])
    return dict(best=best, w=w, upper=best + max(ub, 0) / pmin, nodes=steps)

def triples(U, P, w0, tol=1e-9):
    """best blend of at most three groups: exact pairs, then local ascent on every triple of a shortlist"""
    K = len(U); base, bw = pairs(U, P); M = U - base * P; best, w = base, bw
    # a triple can only beat `base` if its 3x3 block of U - base*P is not negative on the simplex
    I, J, L = [np.array(v) for v in zip(*[(i, j, l) for i in range(K) for j in range(i + 1, K) for l in range(j + 1, K)])]
    a = np.stack([M[I, I], M[J, J], M[L, L]]); b = np.stack([M[I, J], M[I, L], M[J, L]])
    # interior stationary point of the 3x3 form, by cofactors
    c0 = np.stack([a[1] * a[2] - b[2]**2 - b[0] * a[2] + b[1] * b[2] + b[0] * b[2] - b[1] * a[1],
                   a[0] * a[2] - b[1]**2 - b[0] * a[2] + b[1] * b[2] + b[0] * b[1] - b[2] * a[0],
                   a[0] * a[1] - b[0]**2 + b[0] * b[2] - b[1] * a[1] + b[0] * b[1] - b[2] * a[0]])
    s = c0.sum(0)
    with np.errstate(all='ignore'): x = c0 / s
    ok = np.isfinite(x).all(0) & (x > 0).all(0)
    val = np.full(len(I), -np.inf); xo = x[:, ok]
    val[ok] = (a[:, ok] * xo**2).sum(0) + 2 * (b[0, ok] * xo[0] * xo[1] + b[1, ok] * xo[0] * xo[2] + b[2, ok] * xo[1] * xo[2])
    for m in np.flatnonzero(val > tol * 1e-3):
        idx = [I[m], J[m], L[m]]; u, q = U[np.ix_(idx, idx)], P[np.ix_(idx, idx)]; v, y = improve(u, q, x[:, m])
        if v > best: best = v; w = np.zeros(K); w[idx] = y
    return float(best), w

if __name__ == '__main__':
    import itertools
    rng = np.random.default_rng(0); bad = 0; t0 = time.time(); hidden = 0; nodes = []
    for trial in range(60):                                       # against enumeration of all faces, 7 groups
        K, L, n = 7, 12, 60; g = np.repeat(np.arange(K), n); y = (rng.random(K * n) < np.repeat(rng.uniform(.1, .7, K), n)).astype(int)
        y[::n] = 1; y[1::n] = 0; sh = rng.normal(0, .8, (2, K))
        sc = [np.digitize(1.1 * y + sh[m][g] + rng.normal(size=K * n), np.linspace(-2, 3, L - 1)) for m in (0, 1)]
        X = [cross_matrix(c, y, g, K) for c in sc]; p = np.bincount(g, y) / n; U, P = pencil(*X, p)
        # brute-force AUROC of one weighted blend, by direct pair counting
        w = rng.dirichlet(np.ones(K)); W = w[g] / n; d = [np.sign(c[y == 1][:, None] - c[y == 0][None]) / 2 + .5 for c in sc]
        ww = np.outer(W[y == 1], W[y == 0]); direct = (ww * (d[1] - d[0])).sum() / ww.sum(); assert abs(direct - value(U, P, w)) < 1e-12
        def face(k):                                              # exact optimum over faces by Dinkelbach on stationary points
            t = max(np.diag(U) / np.diag(P))
            for _ in range(40):
                M = U - t * P; top = 0; tw = None
                for r in range(1, k + 1):
                    for S in itertools.combinations(range(K), r):
                        m = M[np.ix_(S, S)]
                        try: z = np.linalg.solve(m, np.ones(r))
                        except np.linalg.LinAlgError: continue
                        z = z / z.sum()
                        if z.min() >= 0 and z @ m @ z > top + 1e-15: top = z @ m @ z; tw = (S, z)
                if tw is None: return t
                v = np.zeros(K); v[list(tw[0])] = tw[1]; t = value(U, P, v)
            return t
        r = audit(U, P, 1e-5); f = [face(1), face(2), face(3), face(K)]; nodes.append(r['nodes'])
        assert abs(pairs(U, P)[0] - f[1]) < 1e-9 and abs(triples(U, P, None)[0] - f[2]) < 1e-9, (pairs(U, P)[0], triples(U, P, None)[0], f)
        assert r['best'] <= f[3] + 1e-9 and f[3] <= r['upper'] + 1e-9 and r['upper'] - r['best'] < 2e-5, (r, f)
        lim = certify(U, P, r['best'], r['w'], 1e-4 * P.min(), 3); assert r['best'] + lim[0] / P.min() >= f[3] - 1e-9
        hidden += f[3] > f[0] + 1e-6
    print(f'60 random problems with 7 groups: pairs, triples and global maximum agree with enumeration of all faces; {hidden} have a multi-group optimum; median conic steps {np.median(nodes):.0f}; {time.time() - t0:.0f}s')
