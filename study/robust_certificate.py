"""Certificates for populations, for the AUROC and for average precision, Naive Bayes against gradient boosting.
What differs from weighted_certificate.py: (1) Every constant of the plan comes from a random fifth of the households of the same survey (the pilot);
the certificate uses the other households only. (2) No assumption on the largest weight: the total weight of a household is cut at TAU,
its members in proportion, rounded down. The certified population is the one with these weights. (3) Households may have different laws. The parts are
balanced inside each cell (year, state, PUMA), so only households of one cell need the same law, and both halves represent the same population.
(4) The weights may be off by a share a/b in any pattern. (5) The joint law of the sample may be up to C times the law of
independent draws; the plan then spends delta / C.
Usage: robust_certificate.py TAG auroc|ap regions|divisions|large:N [a/b] [log10 C] [delta] [TAU]     data in data/robust_TAG.npz, see robust_data.py
The search runs in floating point with a margin; lean/CheckDraws.lean decides exactly."""
import sys, time
from fractions import Fraction as F
from math import ceil, floor, log
import numpy as np, scipy.sparse as sp
from population_certificate import REGIONS, DIVISIONS, index
from variance_certificate import kernels, curb, solve, factor
TAU, PILOT, Q = 1000, .2, 12; R = Q * Q
def edges_for(tau): return np.unique(np.r_[np.geomspace(25, tau, 24).round(), tau]).astype(int)
EDGES = edges_for(TAU)
SD = 5.                                                            # margins of the plan in standard errors
RHO = .3678794412; ZE = np.array([.02, .04, .08, .15, .3]); ENDS = {'auroc': (F(-2, 25), F(0)), 'ap': (F(-3, 25), F(0))}; DEN = {'auroc': 100, 'ap': 10000}
up = lambda v, s=9: F(f'{v * (1 + 10.**-s):.{s + 2}e}'); down = lambda v, s=9: F(f'{v * (1 - 10.**-s):.{s + 2}e}')

# ---------- data
def cut(hh, z, w, tau):
    """households with the total weight cut at tau; whole weights"""
    u, i = np.unique(hh, return_inverse=True); tot = np.bincount(i, w).astype(np.int64); w = np.where(tot[i] > tau, w * tau // tot[i], w).astype(np.int64); ok = w > 0; X = sp.csr_matrix((w[ok].astype(float), (i[ok], z[ok])), shape=(len(u), 2 * R)); return X, np.asarray(X.sum(1)).ravel()
def parts(cell, seed):
    """0 pilot, 1 and 2 the halves; inside each cell the halves have the same number of households, two fifths each up to rounding"""
    o = np.lexsort((np.random.default_rng(seed).random(len(cell)), cell)); c = cell[o]; start = np.flatnonzero(np.r_[True, c[1:] != c[:-1]]); n = np.diff(np.r_[start, len(c)]); rank = np.arange(len(c)) - np.repeat(start, n); k = np.repeat(np.rint(n * (1 - PILOT) / 2).astype(int), n); out = np.empty(len(c), int); out[o] = np.where(rank < k, 1, np.where(rank < 2 * k, 2, 0)); return out
class Sample:
    """households with group g, total weight, class, and part: 0 pilot, 1 and 2 the halves. The constants use the largest true weight in a class, (1 + rho) times
    the upper edge"""
    def __init__(s, X, size, g, cell, K, seed, tau=TAU, edges=EDGES, rho=F(0)):
        s.X, s.size, s.g, s.K, s.exact = X, size, g, K, [int(v) * (1 + rho) for v in edges]; s.edges = np.array([float(v) for v in s.exact]); s.exact_top = tau * (1 + rho); s.tau = float(s.exact_top); s.cl = np.searchsorted(edges, size); s.part = parts(cell, seed)
class Sums:
    """sums over the households of a part, by group"""
    def __init__(s, d, part):
        s.d = d; s.rows = [np.flatnonzero((d.g == g) & np.isin(d.part, part)) for g in range(d.K)]; C = len(d.edges); s.T = np.array([np.asarray(d.X[x].sum(0)).ravel() for x in s.rows]); s.W = np.array([d.X[x].T @ d.size[x] for x in s.rows]); s.s2 = np.array([np.bincount(d.cl[x], d.size[x]**2, minlength=C) for x in s.rows]); s.s4 = np.array([(d.size[x]**4).sum() for x in s.rows])
    def heat(s, F, E):
        out = np.zeros((s.d.K, len(s.d.edges), F.shape[1]))
        for g, x in enumerate(s.rows):
            X = s.d.X[x]; v = np.abs(X @ F); v = (v + X @ E if E.any() else v)**2
            for j in range(F.shape[1]): out[g, :, j] = np.bincount(s.d.cl[x], v[:, j], minlength=len(s.d.edges))
        return out

# ---------- pair functions, exact
def auroc_tables(ts, q=Q):
    k = np.rint(2 * kernels(q)).astype(int); r = q * q; out = []
    for t in ts:
        n = t * DEN['auroc'] / 2; assert n.denominator == 1 and DEN['auroc'] % 4 == 0; v = k * (DEN['auroc'] // 4) - int(n); M = np.zeros((2 * r, 2 * r), int); M[:r, r:] = v; M[r:, :r] = v.T; out.append(M)
    return out
def values(lev, n): return np.clip(n - 1 - lev, 0, None)
def hits(val, q=Q):
    """hit, found, flagged by value (rows) and kind of one score: positive then negative of each value"""
    i = np.arange(q)[:, None]; v = np.r_[np.arange(q), np.arange(q)]; pos = np.r_[np.ones(q), np.zeros(q)]; return (v == i) * pos, (v <= i) * pos, (v <= i) * 1.
def ap_tables(slopes, vals, ts, q=Q):
    """slopes[s] = list of (rho, sigma, c, f) as fractions for score s (0 = A, 1 = B); exact whole-number tables"""
    r = q * q; P = []
    for s, sl in enumerate(slopes):
        g = 2 * s - 1; h, fo, fl = [x.astype(int).tolist() for x in hits(None, q)]; line = [sum(a * h[i][v] + b * fo[i][v] - a * b * fl[i][v] for i, (a, b, _, _) in enumerate(sl)) for v in range(2 * q)]
        dev = [[(h[i][v] - b * fl[i][v]) + g * c * (fo[i][v] - a * fl[i][v]) for v in range(2 * q)] for i, (a, b, c, _) in enumerate(sl)]; w = [1 / (4 * c * f) for _, _, c, f in sl]; P.append([[g * (line[u] + line[v]) / 2 + sum(w[i] * dev[i][u] * dev[i][v] for i in range(q)) for v in range(2 * q)] for u in range(2 * q)])
    lev = np.r_[np.arange(r), np.arange(r)]; o = np.r_[np.zeros(r, int), np.ones(r, int)]; ka, kb = vals[0][lev // q] + q * o, vals[1][lev % q] + q * o; out = []
    D = DEN['ap']
    PA, PB = [np.array([[float(x) for x in y] for y in p]) for p in P]
    for t in ts:
        M = PB[kb][:, kb] + PA[ka][:, ka] - float(t) * ((1 - o)[:, None] + (1 - o)[None]) / 2; V = M * D; T = np.ceil(V).astype(int); near = np.abs(V - np.rint(V)) < 1e-6
        for u, v in np.argwhere(near): T[u, v] = ceil((P[1][kb[u]][kb[v]] + P[0][ka[u]][ka[v]] - t * F(int(2 - o[u] - o[v]), 2)) * D)
        assert (T == T.T).all(); out.append(T)
    return out

# ---------- the plan, from the pilot
def tune(m1, m2, S, D, m, f, b, top, edge):
    """constants for one pair on a grid; returns the grid of exponents e and theta, and the constants"""
    th = np.geomspace(1e-4, .95, 160)[:, None] / (m * top); z = ZE[None]; a2 = th * m; c2 = curb(np.minimum(a2 * top, .97)); ka = np.zeros((160, 5)); ok = np.ones((160, 5), bool)
    for _ in range(40):
        eb = c2 * th**2 / (1 - ka); La = th * f + 2 * b * m * eb * D; a1 = La; ok &= a1 * top < .95; a1 = np.minimum(a1, .95 / top); last = ka; ka = 1e-3 + 4.05 * curb(a1 * top) * (1 + 1 / z) * eb * S; ok &= ka < .8; ka = np.minimum(ka, .8)
    ok &= np.abs(ka - last) < 1e-3; e = sum(curb(a1 * edge[c]) * (1 + z) * th**2 * m1[c] + curb(a2 * edge[c]) * th**2 / (1 - ka) * m2[c] for c in range(len(edge))); return np.where(ok, e, np.inf), th
def knob(x, m, f, b, S, D, top, l):
    """exact constants that satisfy the conditions of the theorem"""
    th, z = up(x[0]), F(str(x[1])); ka = F(1, 1000); fm, fS, fD = up(m), up(S), up(D)
    for _ in range(60):
        a2 = up(float(th * fm)); eb = curb(a2 * top) * th**2 / (1 - ka); a1 = up(float(th * up(f) + 2 * b * fm * eb * fD)); assert a1 * top < 1 and a2 * top < 1; s = up(float(eb * fS)); k2 = up(float(4 * curb(a1 * top) * (1 + 1 / z) * s)); assert k2 < 1
        if k2 <= ka: break
        ka = up(float(k2) * 1.0001)
    assert k2 <= ka; return th, z, a1, a2, ka, s, a1, l
class Plan: pass
def make_plan(d, name, rho, delta, slopes=None, vals=None, extra=0, tables=None):
    """everything that is fixed before the other households are used. rho = a/b as a fraction"""
    p = Plan(); K, edge, top = d.K, d.edges, d.exact_top; p.rho, p.delta, p.K, p.metric, p.slopes, p.vals = rho, delta, K, name, slopes, vals; p.ts = ENDS[name]; p.tables = tables or (auroc_tables(p.ts) if name == 'auroc' else ap_tables(slopes, vals, p.ts)); Pi = d.pilot; fac = (1 - PILOT) / PILOT; o = 1 + float(rho); r0 = float(rho); p.knobs, p.gates, p.lines = {}, {}, {}; shift = log(.05 / float(delta)); tests = 2 * K + extra * K; L0 = ceil(log(tests / .001) + shift); LS = np.arange(5 + int(shift), 30 + int(shift)); jobs = []; mass = Pi.T * fac; pos = np.r_[np.ones(R), np.zeros(R)]
    for e, T in enumerate(p.tables):
        M = T / DEN[name]; Ma, M2 = np.abs(M), M**2; b = F(int(np.abs(T).max()), DEN[name]); bf = float(b); f0, g0 = Pi.T @ M, Pi.T @ Ma; B0, E0 = np.abs(f0) + r0 * g0, r0 * (np.abs(f0) + (1 + r0) * g0); se = np.sqrt(Pi.W @ M2) * np.sqrt(fac**2 + fac); f = fac * B0 + SD * se; s2 = Pi.s2.sum(1); D0 = fac * s2 + SD * np.sqrt(fac**2 + fac) * np.sqrt(Pi.s4); W = Pi.W * (D0 / s2)[:, None]; q0 = W @ M2 * o**2
        th = np.geomspace(1e-4, .95, 300)[:, None, None] / (bf * d.tau); v = (f + (L0 + curb(th * bf * d.tau) * th**2 * q0) / th).max(2); i = v.argmin(0); m = v.min(0) * 1.001
        for g in range(K): t = down(th[i[g], 0, 0]); p.gates[e, g] = (up(m[g]), t, t * b, L0)
        H0 = Pi.heat(f0.T, E0.T) * fac**3
        for g in range(K):
            for h in range(g, K):
                hf = 1. if g != h else .5; S = o**4 * float(W[g] @ M2 @ W[h]) * hf**2; D = o**2 * D0[h] * hf; fh = f[h].max() * (1 if g != h else .5 * (1 + .02)) + (0 if g != h else SD * se[h].max() * .5); E, th = tune(H0[g, :, h] * hf**3 * 1.02, H0[h, :, g] * hf**3 * 1.02, S, D, m[g], fh, bf, d.tau, edge); Wt = float(mass[g] @ M @ mass[h]) * hf**2 + (2 * r0 + r0**2) * float(mass[g] @ Ma @ mass[h]) * hf**2
                w = mass[g] * hf, mass[h] * hf; Mt = (w[0][:R].sum() * w[1][R:].sum() + w[0][R:].sum() * w[1][:R].sum()) / 2 if name == 'auroc' else (w[0][:R].sum() * w[1].sum() + w[0].sum() * w[1][:R].sum()) / 2
                x = (E[None] + LS[:, None, None]) / th; j = x.reshape(len(LS), -1).argmin(1); jobs.append((e, g, h, Wt, x.reshape(len(LS), -1).min(1), Mt, [(float(th[a // 5, 0]), float(ZE[a % 5])) for a in j], (m[g], fh, b, S, D, top)))
    W, E, M = np.array([j[3] for j in jobs]), np.array([j[4] for j in jobs]), np.array([j[5] for j in jobs]); t = np.array([float(p.ts[j[0]]) for j in jobs]); budget = float(delta) * .999 - tests * RHO**L0; assert np.isfinite(E).any(1).all(), 'no constants for some pair'
    def choose(lev): ok = W[:, None] + E <= ((lev - t) * M)[:, None]; return np.where(ok.any(1), len(LS) - 1 - ok[:, ::-1].argmax(1), -1)
    lo, hi = -1., 500.
    for _ in range(50): mid = (lo + hi) / 2; c = choose(mid); good = (c >= 0).all() and (RHO**LS[c]).sum() <= budget; lo, hi = (lo, mid) if good else (mid, hi)
    for (e, g, h, _, _, _, x, a), i in zip(jobs, choose(hi)): p.knobs[e, g, h] = knob(x[i], *a, int(LS[i]))
    p.level = hi; p.planned = [np.zeros((K, K)) for _ in p.ts]
    for (e, g, h, w, E, _, x, a), i in zip(jobs, choose(hi)): p.planned[e][g, h] = p.planned[e][h, g] = (w + E[i]) * (1 if g != h else 4)
    p.shares = []
    if name == 'ap':
        for s in (0, 1):
            fl = hits(None)[2]; lev = np.r_[np.arange(R), np.arange(R)]; v = vals[s][lev // Q if s == 0 else lev % Q]
            for i in range(Q):
                h = np.array([ceil((slopes[s][i][3] - int(x <= i)) * DEN['ap']) for x in v]); p.shares.append(h)
                for g in range(K): V = o**2 * float(Pi.W[g] * fac @ (h / DEN['ap'])**2); t = down(min((L0 / (.55 * max(V, 1e-9)))**.5, .9 / d.tau)); p.lines[len(p.shares) - 1, g] = (t, t, L0)
    return p
def slopes_for(d, cmin, delta, rho, K):
    """references, c and f for average precision, from the pilot"""
    Pi = d.pilot; T = Pi.T / Pi.T.sum(1, keepdims=True); fac = (1 - PILOT) / PILOT; l = np.r_[np.arange(R), np.arange(R)]; pos = np.r_[np.ones(R), np.zeros(R)]; vals, feats = [], []
    for s in (0, 1): lev = l // Q if s == 0 else l % Q; n = lev[T.sum(0) > 0].max() + 1; vals.append((values(np.arange(Q), n), int(n))); v = vals[s][0][lev]; i = np.arange(Q)[:, None]; feats.append(((v == i) * pos, (v <= i) * pos, (v <= i) * 1.))
    ell = log(26 * K / .001) + log(.05 / float(delta)); f = []
    for s in (0, 1):
        sh = T @ feats[s][2].T; tot = Pi.T.sum(1) * fac; V = Pi.W * fac @ (feats[s][2].T - sh.min(0))**2 * (1 + float(rho))**2; th = np.minimum(np.sqrt(ell / (.55 * np.maximum(V, 1e-9))), .9 / d.tau); cost = (ell + curb(th * d.tau) * th**2 * V) / th / tot[:, None] + SD * np.sqrt(V * (1 + 1 / fac)) / tot[:, None] + 2 * float(rho) * sh; x = (sh - cost).min(0); x[feats[s][2].all(1)] = 1; f.append(x)
    if min(x.min() for x in f) <= 0: return None
    def kernel(w):
        K_ = np.zeros((2 * R, 2 * R)); par = []
        for s in (0, 1):
            P, U, N = feats[s]; g = 2 * s - 1; n = w @ (T @ N.T); a, b = w @ (T @ U.T) / n, w @ (T @ P.T) / n; X, Y = T @ (P - b[:, None] * N).T, T @ (U - a[:, None] * N).T; c = np.clip(np.sqrt((X**2).max(0) / np.maximum((Y**2).max(0), 1e-14)), cmin, 1 / cmin); D = (P - b[:, None] * N) + g * c[:, None] * (U - a[:, None] * N); lin = g * ((a[:, None] * P + b[:, None] * U - (a * b)[:, None] * N).sum(0)); K_ += (lin[:, None] + lin[None]) / 2 + D.T @ (D / (4 * c * f[s])[:, None]); par.append((a, b, c, f[s]))
        return K_, par
    def sup(K_):
        A = T @ K_ @ T.T; q = T[:, :R].sum(1); x = np.linspace(0, 1, 101)[:, None, None]; v = (x**2 * np.diag(A)[:, None] + (1 - x)**2 * np.diag(A) + 2 * x * (1 - x) * A) / (x * q[:, None] + (1 - x) * q); i = np.unravel_index(v.argmax(), v.shape); y = np.zeros(K); y[i[1]] += x[i[0], 0, 0]; y[i[2]] += 1 - x[i[0], 0, 0]; return v.max(), y
    w = np.full(K, 1 / K); best = (9.,)
    for it in range(40): v, x = sup(kernel(w)[0]); best = min(best, (v, tuple(w))); w = w * (1 - 1 / (it + 3)) + x / (it + 3)
    par = kernel(np.array(best[1]))[1]; out = [[(F(round(a[i] * 1000), 1000), F(round(b[i] * 1000), 1000), F(max(round(c[i] * 1000), 1), 1000), F(floor(fl[i] * 10000), 10000)) for i in range(Q)] for a, b, c, fl in par]
    return (out, [v[0] for v in vals], [v[1] for v in vals]) if all(x[3] > 0 for s in out for x in s) else None
def plan_all(d, name, rho, delta):
    """for average precision the smallest c is also chosen by the planned level"""
    d.pilot = Sums(d, [0])
    if name == 'auroc': return make_plan(d, name, rho, delta)
    best = None
    for cmin in (.03, .06, .1, .2):
        s = slopes_for(d, cmin, delta, rho, d.K)
        if s is None: continue
        try: p = make_plan(d, name, rho, delta, s[0], s[1], 2 * Q)
        except (AssertionError, ValueError): continue
        p.used = s[2]; x = solve(normal(p.planned, d)); p.score = (0, x) if x is not None else (1, p.level)
        if best is None or p.score < best.score: best = p
    assert best is not None, 'no plan'; return best
def scale(d): return d.pilot.T.sum(1) * (1 - PILOT) / PILOT
def normal(M, d): s = scale(d); return [x / np.outer(s, s) for x in M]

# ---------- the certificate, from the other households
def ceilings(d, p):
    """upper bounds for the pairs of groups in floating point; raises if a range or a test of the plan fails"""
    A1, A2 = Sums(d, [1]), Sums(d, [2]); K, r0 = d.K, float(p.rho); o = 1 + r0; edge = d.edges; T, W, s2 = A1.T + A2.T, A1.W + A2.W, A1.s2 + A2.s2; out = []; tol = 1 - 1e-9
    for e, t in enumerate(p.tables):
        M = t / DEN[p.metric]; Ma, M2 = np.abs(M), M**2; b = np.abs(M).max(); X = np.zeros((K, K))
        def look(a): f, g = a @ M, a @ Ma; return f, np.abs(f) + r0 * g, r0 * (np.abs(f) + (1 + r0) * g)
        (f, B, E), (f1, B1, E1), (f2, B2, E2) = look(T), look(A1.T), look(A2.T); H = A1.heat(f.T, E.T) + A2.heat(f.T, E.T); H1, H2 = A1.heat(f2.T, E2.T), A2.heat(f1.T, E1.T); sq = W @ M2
        for g in range(K):
            m, th, a, l = map(float, p.gates[e, g]); assert (B[g] + (l + curb(a * d.tau) * th**2 * o**2 * sq[g]) / th).max() <= m * tol, 'the test of m fails'
        for g in range(K):
            for h in range(g, K):
                th, z, a1, a2, ka, s, La, l = map(float, p.knobs[e, g, h]); m = float(p.gates[e, g][0]); pull = lambda v: curb(a2 * v) * th**2 / (1 - ka); push = lambda v: curb(a1 * v) * (1 + z) * th**2
                Tx, Wx, fx, Ex, Ty, Wy, By, sy, h1, h2 = (T[g], W[g], f[g], E[g], T[h], W[h], B[h], s2[h], H[g, :, h], H[h, :, g]) if g != h else (A1.T[g], A1.W[g], f1[g], E1[g], A2.T[g], A2.W[g], B2[g], A2.s2[g], H1[g, :, g], H2[g, :, g])
                assert th * By.max() + 2 * b * m * o**2 * (pull(edge) * sy).sum() <= La * tol and pull(d.tau) * o**4 * (Wx @ M2 @ Wy) <= s * tol, 'a range of the plan is left'
                X[g, h] = X[h, g] = (Ty @ (fx + Ex) + ((push(edge) * h1).sum() + (pull(edge) * h2).sum() + l) / th) * (1 if g != h else 4)
        out.append(X)
    if p.metric == 'ap':
        for (j, g), (th, a, l) in p.lines.items():
            h = p.shares[j] / DEN['ap']; th = float(th); assert h.max() <= 0 or T[g] @ (h + r0 * np.abs(h)) + (l + curb(th * d.tau) * th**2 * o**2 * (W[g] @ h**2)) / th <= -1e-9 * T[g].sum(), 'the test of a flagged share fails'
    return out
def certify(d, p):
    C = [x + 1e-9 for x in normal(ceilings(d, p), d)]; x = solve(C); assert x is not None, 'no certificate'
    t0, t1 = p.ts; bound = F(ceil((float(t0) + x * float(t1 - t0) + 1e-4) * 1000), 1000); x = (bound - t0) / (t1 - t0); assert 0 <= x <= 1, 'no certificate'; cert = factor([[[F(ceil((v + 1e-9) * 2**48), 2**48) for v in y] for y in M] for M in C], x); assert cert, 'no exact certificate'; return bound, x, cert
def true_max(d, name, vals=None, parts=(1, 2), T=None):
    """largest difference over blends of two groups, on the sample itself"""
    if T is None: T = Sums(d, list(parts)).T
    w = np.linspace(0, 1, 201)[:, None, None, None]; T = T / T.sum(1, keepdims=True); X = w * T[:, None] + (1 - w) * T[None]
    P, N = X[..., :R].reshape(X.shape[:-1] + (Q, Q)), X[..., R:].reshape(X.shape[:-1] + (Q, Q)); return (metric(name, P.sum(-2), N.sum(-2)) - metric(name, P.sum(-1), N.sum(-1))).max()
def metric(name, p, n):
    if name == 'auroc': return (p * (np.cumsum(n, -1) - n / 2)).sum(-1) / (p.sum(-1) * n.sum(-1))
    p, n = p[..., ::-1], n[..., ::-1]; U = np.cumsum(p, -1); return (p * U / np.maximum(U + np.cumsum(n, -1), 1e-300)).sum(-1) / p.sum(-1)

# ---------- files
def write_plan(path, d, p):
    K = p.K; line = lambda v: ' '.join(map(str, v)); used = p.used if p.metric == 'ap' else (Q, Q)
    open(path, 'w').write('\n'.join([line([int(p.metric == 'ap'), K, Q, p.delta, len(d.edges) - 1, d.exact_top, p.rho.numerator, p.rho.denominator, DEN[p.metric], DEN['ap'], *p.ts, *used]), line(d.exact)] + ([line(x) for s in p.slopes for x in s] if p.metric == 'ap' else []) + [line(p.knobs[e, g, h]) for e in (0, 1) for g in range(K) for h in range(g, K)] + [line(p.gates[e, g]) for e in (0, 1) for g in range(K)] + ([line(p.lines[j, g]) for j in range(2 * Q) for g in range(K)] if p.metric == 'ap' else [])) + '\n')
def write_sample(path, d, x, cert):
    s = [F(int(v)) for v in scale(d)]; K = d.K; L, _, dd = cert; line = lambda v: ' '.join(map(str, v)); out = [str(x)] + [line([L[i][j] * s[i] for j in range(K)]) for i in range(K)] + [line(dd)]
    for g in range(K):
        for part in (1, 2):
            rows = np.flatnonzero((d.g == g) & (d.part == part))
            for c in range(len(d.edges)):
                r = rows[d.cl[rows] == c]; X = d.X[r]; code = (X.indices + 2 * R * X.data.astype(np.int64)).tolist(); ptr = X.indptr.tolist(); out.append(str(len(r))); out.extend(line([b - a] + code[a:b]) for a, b in zip(ptr[:-1], ptr[1:]))
    open(path, 'w').write('\n'.join(out) + '\n')

def groups_of(name):
    """state -> group; large:N means the states with at least N sampled households in 2019, whatever the year of the data"""
    if ':' in name: x = np.load('data/robust_2019.npz'); count = np.bincount(x['st'][np.unique(x['hh'], return_index=True)[1]], minlength=100); idx = {int(s): i for i, s in enumerate(s for s in range(100) if count[s] >= int(name.split(':')[1]))}
    else: idx = {'regions': index(REGIONS), 'divisions': index(DIVISIONS)}[name]
    look = np.full(100, -1); look[list(idx)] = list(idx.values()); return look, max(idx.values()) + 1
def open_data(tag, name, seed, rho=F(0), tau=TAU):
    x = np.load(f'data/robust_{tag}.npz'); hh, z, w, st = x['hh'], x['z'], x['w'], x['st']; first = np.unique(hh, return_index=True)[1]; look, K = groups_of(name); X, size = cut(hh, z, w, tau); d = Sample(X, size, look[st[first]], x['cell'][first], K, seed, tau, edges_for(tau), rho); d.kept = size.sum() / w.sum(); return d
def run(tag, name, sets, rho=F(0), logC=0, delta=F(1, 20), tau=TAU, seed=2026, keep=True, folder='results/robust_'):
    t0 = time.time(); d = open_data(tag, sets, seed, rho, tau); delta = delta / 10**logC; base = f"{folder}{tag}_{name}_{sets.replace(':', '_')}" + (f'_w{rho.numerator}-{rho.denominator}' if rho else '') + (f'_c{logC}' if logC else '') + (f'_t{tau}' if tau != TAU else '')
    out = dict(tag=tag, metric=name, sets=sets, groups=d.K, households=int((d.g >= 0).sum()), tau=tau, kept=round(float(d.kept), 5), rho=str(rho), logC=logC, delta=str(delta), sample=round(float(true_max(d, name)), 4), planned=None, bound=None, file=None, note='')
    try:
        p = plan_all(d, name, rho, delta); out['planned'] = round(float(p.level), 4); bound, x, cert = certify(d, p); out['bound'] = float(bound)
        if keep: write_plan(base + '_plan.txt', d, p); write_sample(base + '_sample.txt', d, x, cert); out['file'] = base
    except (AssertionError, ValueError) as err: out['note'] = str(err) or 'no certificate'
    out['seconds'] = round(time.time() - t0); return out
if __name__ == '__main__':
    a = sys.argv[1:]; print(run(*a[:3], F(a[3]) if len(a) > 3 else F(0), int(a[4]) if len(a) > 4 else 0, F(a[5]) if len(a) > 5 else F(1, 20), int(a[6]) if len(a) > 6 else TAU), flush=True)
