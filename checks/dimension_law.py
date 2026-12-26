"""Dimension law: for vector forecasts in [0,1]^d and the kernel |x|^q the sparsity gap is k^-(1+q/d) + eps k^-(1+(q-1)/d).

Lower bound: the explicit family with Gaussian hats, everything in closed form, all supports enumerated.
Upper bound: random blends that match moments on the adaptive dyadic partition.
"""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
from scipy.special import gamma as G, hyp1f1

def power(z2, s2, a, d):
    """E|Z|^a for Z normal in R^d with |mean|^2 = z2 and variance s2 per coordinate"""
    if s2 == 0: return z2**(a / 2)
    return (2 * s2)**(a / 2) * G((d + a) / 2) / G(d / 2) * hyp1f1(-a / 2, d / 2, -z2 / (2 * s2))

def family(pts, d, q, tau, h, c0):
    """quadratic F(m) = T_q(B). Returns the matrix of F(m*) - F(m) in delta and the gradients."""
    c = np.full(d, .5); at = np.array([np.zeros(d), c, np.ones(d)]); om = np.array([.25, .5, .25]); n = len(pts)
    d2 = lambda A, B: ((A[:, None] - B[None])**2).sum(-1); s, s1 = h / 2, h / 4                 # widths of hat and of the error's hat
    both = lambda f, P, R: .5 * (f(d2(P, R)) + f(d2(P, 1 - R)))                                 # hats are symmetric about the centre
    pp = both(lambda z: power(z, 2 * s * s, q, d), pts, pts); po = power(d2(pts, at), s * s, q, d) @ om; oo = om @ power(d2(at, at), 0, q, d) @ om
    kap = d + q - 2; rp = kap * both(lambda z: power(z, s * s + s1 * s1, q - 2, d), pts, pts); ro = kap * power(d2(pts, at), s1 * s1, q - 2, d) @ om
    # I(beta) with beta = om + sum m_i (pi_i - om);  2 int <Phi*beta, de> = -2 tau h sum m_i int div(Phi*beta) dpi~_i
    Q = pp - po[:, None] - po[None] + oo; L = 2 * (po - oo); R = -2 * tau * h * (rp - ro[:, None]); Lr = -2 * tau * h * ro
    M = -(Q + (R + R.T) / 2); m = np.full(n, 2 * c0 / n); g = -(L + Lr) + 2 * M @ m
    return M, g, m

def gap(M, g, m, k):
    """min over k-sparse blends of delta'M delta with sum g_i delta_i = 0 (sign constraints dropped: a lower bound)"""
    n = len(m); S = np.array(list(itertools.combinations(range(n), n - k))); best = np.inf
    for out in S:                                                 # delta = -m on `out`; optimise the rest
        inn = np.setdiff1d(np.arange(n), out); do = -m[out]; A = M[np.ix_(inn, inn)]; b = M[np.ix_(inn, out)] @ do; gi = g[inn]
        X = np.linalg.solve(A, np.c_[b, gi]); lam = (g[out] @ do - gi @ X[:, 0]) / (gi @ X[:, 1]); y = -X[:, 0] - lam * X[:, 1]
        best = min(best, y @ A @ y + 2 * y @ b + do @ M[np.ix_(out, out)] @ do)
    return best

def gap_search(M, g, m, k, rng, starts=3):
    """same minimum by exchange search over supports, for k beyond enumeration; compared with `gap` for k = 4, 8"""
    n = len(m); best = np.inf
    def val(inn):
        out = np.setdiff1d(np.arange(n), inn); do = -m[out]; A = M[np.ix_(inn, inn)]; b = M[np.ix_(inn, out)] @ do; gi = g[inn]
        X = np.linalg.solve(A, np.c_[b, gi]); lam = (g[out] @ do - gi @ X[:, 0]) / (gi @ X[:, 1]); y = -X[:, 0] - lam * X[:, 1]
        return y @ A @ y + 2 * y @ b + do @ M[np.ix_(out, out)] @ do
    for _ in range(starts):
        inn = rng.choice(n, k, False); v = val(inn); fail = 0
        while fail < 12 * n:
            j = rng.integers(k); o = rng.choice(np.setdiff1d(np.arange(n), inn)); t = inn.copy(); t[j] = o; u = val(t)
            if u < v * (1 - 1e-9): inn, v, fail = t, u, 0
            else: fail += 1
        best = min(best, v)
    return best

def spread(n, d, rng):
    """n well separated points in the unit cube (Lloyd iterations on a cloud)"""
    X = rng.random((6000, d)); P = X[:n].copy()
    for _ in range(60):
        a = ((X[:, None] - P[None])**2).sum(-1).argmin(1); P = np.array([X[a == i].mean(0) if (a == i).any() else P[i] for i in range(n)])
    return P

def partition(X, w, m, alpha, d):
    """adaptive dyadic cubes: side <= m^(-1/d), mass * side^alpha <= m^-(1+alpha/d). Returns a cell index per point."""
    j = int(np.ceil(np.log2(m) / d)); tau = m**-(1 + alpha / d); done = []; todo = [(j, np.flatnonzero((np.floor(X * 2**j) == c).all(1))) for c in np.unique(np.floor(X * 2**j), axis=0)]
    while todo:
        j, i = todo.pop()
        if w[i].sum() * 2.0**(-j * alpha) <= tau: done.append(i); continue
        sub = np.floor(X[i] * 2**(j + 1))
        for c in np.unique(sub, axis=0): todo.append((j + 1, i[(sub == c).all(1)]))
    return done

def sparse_blend(L, w, rng):
    """vertex of {v >= 0 : v L = w L}, chosen by a random linear objective"""
    r = linprog(rng.normal(size=len(w)), A_eq=L.T, b_eq=w @ L, bounds=[(0, None)] * len(w), method='highs-ds'); return r.x if r.status == 0 else None

def lower(d, q):
    rng = np.random.default_rng(int(100 * d + 10 * q)); out = {0.0: [], 1 / 32: []}; ks = (4, 8, 16, 32); worst = 0
    for k in ks:
        P = .53 + .14 * spread(2 * k, d, rng); sep = .14 * (2 * k)**(-1 / d)
        for tau in out:
            M, g, m = family(P, d, q, tau, sep / 8, .02); assert np.linalg.eigvalsh(M)[0] > 0 and g.min() > 0
            v = gap_search(M, g, m, k, rng, 12 if k <= 16 else 5)
            if k <= 8: e = gap(M, g, m, k); assert e <= v * (1 + 1e-9); worst = max(worst, v / e - 1); v = e   # enumeration
            out[tau].append(v)
    a, b = np.array(out[0.0]), np.array(out[1 / 32]); f = lambda v: ' '.join('%.2f' % t for t in np.diff(np.log(v)) / np.diff(np.log(ks)))
    return f'  d={d} q={q}: calibrated {f(a)} (law {-(1 + q / d):.2f}) | error part {f(b - a)} (law {-(1 + (q - 1) / d):.2f}) | search above enumeration by at most {worst:.1%} at k = 4, 8'

if __name__ == '__main__':
    from multiprocessing import Pool
    rng = np.random.default_rng(0)
    print('lower family: local exponents of the gap for k = 4, 8, 16, 32 with spacing k^(-1/d)')
    with Pool(6) as pool: print('\n'.join(pool.starmap(lower, [(d, q) for d in (1, 2, 3) for q in (1.25, 1.75)])))
    print('upper bound: energy loss of matched blends, exponent in the number of groups used')
    for d, q in ((1, 1.0), (1, 1.5), (2, 1.0), (2, 1.5)):
        s = 3 if d == 2 else 2; mono = [e for e in itertools.product(range(s + 1), repeat=d) if sum(e) <= s]
        for kind in ('spread', 'clustered'):
            n = 5000; X = rng.random((n, d)) if kind == 'spread' else np.clip(rng.random((8, d))[rng.integers(0, 8, n)] + rng.standard_cauchy((n, d)) * .01, 0, 1 - 1e-9)
            w = np.full(n, 1 / n); used, loss = [], []; D = np.sqrt(((X[:, None] - X[None])**2).sum(-1))**q
            for m in (2, 4, 8, 16, 32, 64):
                cells = partition(X, w, m, q, d); v = np.zeros(n)
                for i in cells:
                    c = X[i].mean(0); r = max(np.abs(X[i] - c).max(), 1e-12); F = np.stack([np.prod(((X[i] - c) / r)**np.array(e), 1) for e in mono], 1)
                    y = sparse_blend(F, w[i], rng) if len(i) > len(mono) else w[i]; v[i] = w[i] if y is None else y
                used.append((v > 1e-12).sum()); loss.append(-(v - w) @ D @ (v - w))
            u, l = np.array(used), np.array(loss); keep = u < n / 4; assert (l * u**(1 + q / d)).max() < 5
            print(f'  d={d} q={q} {kind:9s} groups {u.tolist()} loss*groups^(1+q/d) {np.round(l * u**(1 + q / d), 3).tolist()} slope {np.polyfit(np.log(u[keep]), np.log(l[keep]), 1)[0]:.2f} (law {-(1 + q / d):.2f})')
