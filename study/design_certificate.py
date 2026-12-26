"""Certificates for populations from samples without replacement, Naive Bayes against gradient boosting, for the AUROC and for average precision.
What differs from robust_certificate.py: (1) Every constant of the plan comes from an earlier year. All households of the new year are used in every sum. (2) The
households of a group may be drawn without replacement, inside any strata and with any rates; the program does not need to know them. (3) A sample without replacement
cannot be split into independent halves. For the entries inside a group the pair function is written with squares of linear functions, k <= sum_i lam_i F_i F_i, and
sum lam_i z_i^2 = c sum 2 lam_i r_i z_i - c^2 sum lam_i r_i^2 + sum lam_i (z_i - c r_i)^2, with references r_i from the earlier year; every term is a sum over single households.
Usage: design_certificate.py OLD NEW auroc|ap regions|divisions|large:N [a/b] [log10 C] [delta] [TAU]     data in data/robust_TAG.npz, see robust_data.py
The search runs in floating point with a margin; lean/CheckDesign.lean decides exactly."""
import sys, time
from fractions import Fraction as F
from math import ceil, log
import numpy as np
import robust_certificate as rc
from robust_certificate import Q, R, SD, ZE, RHO, DEN, up, down, tune, knob, Sums, ap_tables, auroc_tables
from variance_certificate import curb, solve, factor
ENDS = {'auroc': (F(-1, 10), F(0)), 'ap': (F(-3, 25), F(0))}
DRIFT = .10                                                        # the plan allows sums of the new year above those of the earlier year by this share, plus SD standard errors
WIDE = 10**6; LAMBDA = 10**18; REST = .02; BOX = .12; RANGE = .05; SHARE = .92                  # denominators of the squares and of their coefficients; shares of delta for the tests and for the intervals of the squares; weight of rare kinds in the squares; margin for flagged shares

def whole(d): d.part[:] = 1; return Sums(d, [1])
def mirror(tables, name, d, O, slack):
    """squares for both end points: rows phi (whole numbers over WIDE), coefficients as fractions, the last row constant"""
    K = d.K; mass = O.T.sum(1); pos = O.T[:, :R].sum(1); norm = pos * (mass - pos) if name == 'auroc' else pos * mass; A = np.zeros((2 * R, 2 * R))
    for g, x in enumerate(O.rows): A += (d.X[x].T @ d.X[x]).toarray() / norm[g]
    A += np.eye(2 * R) * RANGE * slack * d.tau**2 * (1 / norm).sum(); w, V = np.linalg.eigh(A); H = V * np.sqrt(w); Hi = V / np.sqrt(w); rows, lams = [], []; extra = []; size = (mass**2 / norm).max()
    for T in tables:
        M = T / DEN[name]; e, X = np.linalg.eigh(H.T @ M @ H); o = np.argsort(-np.abs(e)); best = None
        for r in range(12, 61, 4):
            i = o[:r]; f = (Hi @ X[:, i]).T; s = np.abs(f).max(1); phi = np.rint(f / s[:, None] * WIDE).astype(np.int64); lam = e[i] * s**2; f = phi / WIDE; rest = max((M - (f.T * lam) @ f).max(), 0) + 1e-9
            cost = 2 * slack * np.maximum(e[i], 0).sum() + rest * size
            if best is None or cost < best[0]: best = (cost, phi, lam)
        phi, lam = best[1], [F(f'{v:.12e}') for v in best[2]]; p = phi.astype(object); n = [int(l * LAMBDA) for l in lam]; low = sum(n[i] * np.outer(p[i], p[i]) for i in range(len(n)))       # exact, over LAMBDA WIDE^2
        gap = max(F(int(T[u, v]), DEN[name]) - F(int(low[u, v]), LAMBDA * WIDE**2) for u in range(2 * R) for v in range(2 * R)); rows.append(phi); lams.append([F(k, LAMBDA) for k in n]); extra.append(F(ceil((max(float(gap), 0) + 1e-12) * LAMBDA), LAMBDA))
    m0, m1 = len(rows[0]), len(rows[1]); phi = np.vstack([rows[0], rows[1], np.full((1, 2 * R), WIDE)]); return phi, [lams[0] + [F(0)] * m1 + [extra[0]], [F(0)] * m0 + lams[1] + [extra[1]]]
class Plan: pass
def reach(l, V, cap):
    """best theta for a linear function with the sum of squares V, and the error"""
    l, V = np.broadcast_arrays(np.asarray(l, float), np.asarray(V, float)); x = np.geomspace(1e-5, .9, 400); th = x / cap; e = (l[..., None] + curb(x) * th**2 * V[..., None]) / th; i = e.argmin(-1); return th[i], np.take_along_axis(e, i[..., None], -1)[..., 0]
def make_plan(d, name, rho, delta, slopes=None, vals=None, extra=0):
    """everything that is fixed before the new year is read; d is the earlier year"""
    p = Plan(); O = d.old; K, edge, top, tau = d.K, d.edges, d.exact_top, d.tau; p.rho, p.delta, p.K, p.metric, p.slopes, p.vals, p.ts = rho, delta, K, name, slopes, vals, ENDS[name]; p.tables = auroc_tables(p.ts) if name == 'auroc' else ap_tables(slopes, vals, p.ts); r0 = float(rho); o = 1 + r0; grow = 1 + DRIFT; two = 2**.5; dl = float(delta)
    tests = 2 * K + extra * K; L0 = ceil(log(tests / (REST * dl))); LU = log(60 * K / (BOX * dl)); LS = np.arange(int(log(1 / dl)) + 2, int(log(1 / dl)) + 27); jobs = []; p.knobs, p.gates, p.lines, p.U, p.W = {}, {}, {}, {}, {}; mass = O.T
    p.phi, p.lam = mirror(p.tables, name, d, O, LU); m = len(p.phi); f = p.phi / WIDE; good = [i for i in range(m) if max(p.lam[0][i], p.lam[1][i]) > 0]; p.ref = [[F(int(x), 1) for x in np.rint(row)] for row in mass @ f.T]; p.tau, p.B = {}, {}
    lamp = np.array([[max(float(x), 0) for x in y] for y in p.lam]); V = O.heat(f.T, r0 * np.abs(f).T).sum(1).T; share = lamp.sum(0)[:, None] * V; share = share / share.sum(0)    # a square gets a part of the error probability in proportion to its size
    for i in range(m):
        for g in range(K): l = min(ceil(log(2 * K / (BOX * dl * max(share[i, g], 1e-30)))), 60) if i in good else 99; th = down(float(reach(l, V[i, g] * grow, tau)[0])) if i in good else down(.1 / tau); p.U[i, g] = (th, th, l)
    for e, T in enumerate(p.tables):
        lam = [[2 * p.lam[e][i] * p.ref[g][i] for i in range(m)] for g in range(K)]
        for g in range(K): t = [ceil(sum(lam[g][i] * int(p.phi[i, v]) for i in range(m) if lam[g][i])) for v in range(2 * R)]; p.tau[e, g] = t; p.B[e, g] = F(max(map(abs, t)), WIDE)
    p.spent = 0.
    for e, T in enumerate(p.tables):
        M = T / DEN[name]; Ma, M2 = np.abs(M), M**2; b = F(int(np.abs(T).max()), DEN[name]); bf = float(b); f0, g0 = mass @ M, mass @ Ma; B0, E0 = np.abs(f0) + r0 * g0, r0 * (np.abs(f0) + (1 + r0) * g0); se = np.sqrt(O.W @ M2) * two; ft = grow * B0 + SD * se; s2 = O.s2.sum(1); D0 = grow * s2 + SD * two * np.sqrt(O.s4); W = O.W * (D0 / s2)[:, None]; q0 = W @ M2 * o**2
        th = np.geomspace(1e-4, .95, 300)[:, None, None] / (bf * tau); v = (ft + (L0 + curb(th * bf * tau) * th**2 * q0) / th).max(2); i = v.argmin(0); mm = v.min(0) * 1.001
        for g in range(K): t = down(th[i[g], 0, 0]); p.gates[e, g] = (up(mm[g]), t, t * b, L0)
        H0 = O.heat(f0.T, E0.T)
        for g in range(K):
            Mg = mass[g, :R].sum() * (mass[g, R:].sum() if name == 'auroc' else mass[g].sum())
            for h in range(g + 1, K):
                S = o**4 * float(W[g] @ M2 @ W[h]); D = o**2 * D0[h]; fh = ft[h].max(); E, tt = tune(H0[g, :, h] * 1.02, H0[h, :, g] * 1.02, S, D, mm[g], fh, bf, tau, edge); Wt = float(mass[g] @ M @ mass[h]) + (2 * r0 + r0**2) * float(mass[g] @ Ma @ mass[h]); w = mass[g], mass[h]; Mt = (w[0][:R].sum() * w[1][R:].sum() + w[0][R:].sum() * w[1][:R].sum()) / 2 if name == 'auroc' else (w[0][:R].sum() * w[1].sum() + w[0].sum() * w[1][:R].sum()) / 2
                x = ((E[None] + LS[:, None, None]) / tt).reshape(len(LS), -1); j = x.argmin(1); jobs.append((e, g, h, Wt, x.min(1), Mt, [(float(tt[a // 5, 0]), float(ZE[a % 5])) for a in j], (mm[g], fh, b, S, D, top)))
            tg = np.array(p.tau[e, g], float) / WIDE; hot = O.heat(tg[:, None], r0 * np.abs(tg)[:, None])[g].sum(); tw, cost = reach(LS, hot, float(p.B[e, g]) * tau); err = np.array([(p.U[i, g][2] + curb(float(p.U[i, g][0]) * tau) * float(p.U[i, g][0])**2 * V[i, g]) / float(p.U[i, g][0]) if lamp[e, i] else 0. for i in range(m)]) + r0 * (np.abs(f) @ mass[g])
            z = f @ mass[g]; second = (lamp[e] * (1.2 * err)**2).sum(); Wt = float((np.array([float(x) for x in p.lam[e]]) * z**2).sum()) + r0 * float(mass[g] @ np.abs(tg)) + second; jobs.append((e, g, g, Wt, cost, Mg, tw, None)); p.second = max(getattr(p, 'second', 0), second / Mg)
    used = tests * RHO**L0 + 2 * sum(RHO**c[2] for c in p.U.values()); W, E, M = np.array([j[3] for j in jobs]), np.array([j[4] for j in jobs]), np.array([j[5] for j in jobs]); t = np.array([float(p.ts[j[0]]) for j in jobs]); budget = dl * .999 - used; assert np.isfinite(E).any(1).all(), 'no constants for some pair'
    def choose(lev): ok = W[:, None] + E <= ((lev - t) * M)[:, None]; return np.where(ok.any(1), len(LS) - 1 - ok[:, ::-1].argmax(1), -1)
    lo, hi = -1., 500.
    for _ in range(50): mid = (lo + hi) / 2; c = choose(mid); fine = (c >= 0).all() and (RHO**LS[c]).sum() <= budget; lo, hi = (lo, mid) if fine else (mid, hi)
    p.level = hi; p.planned = [np.zeros((K, K)) for _ in p.ts]; p.scale = mass.sum(1)
    for (e, g, h, w, E, _, x, a), i in zip(jobs, choose(hi)):
        l = int(LS[i]); p.planned[e][g, h] = p.planned[e][h, g] = w + E[i]
        if g != h: p.knobs[e, g, h] = knob(x[i], *a, l)
        else: th = down(float(x[i])); p.W[e, g] = (th, up(float(th * p.B[e, g])), l)
    p.shares = []
    if name == 'ap':
        for s in (0, 1):
            fl = np.r_[np.arange(R), np.arange(R)]; v = vals[s][fl // Q if s == 0 else fl % Q]
            for i in range(Q):
                h = np.array([ceil((slopes[s][i][3] - int(x <= i)) * DEN['ap']) for x in v]); p.shares.append(h)
                for g in range(K): V = o**2 * float(O.W[g] @ (h / DEN['ap'])**2); t = down(min((L0 / (.55 * max(V, 1e-9)))**.5, .9 / tau)); p.lines[len(p.shares) - 1, g] = (t, t, L0)
    return p
def plan_all(d, name, rho, delta):
    """for average precision the smallest c is also chosen by the planned level"""
    d.old = whole(d)
    if name == 'auroc': return make_plan(d, name, rho, delta)
    d.pilot = d.old; keep, rc.PILOT = rc.PILOT, .5; best = None        # with this value the slopes are planned for a second sample of the same size
    try: S = [rc.slopes_for(d, c, delta, rho, d.K) for c in (.03, .06, .1, .2)]
    finally: rc.PILOT = keep
    for s in S:
        if s is None: continue
        sl = [[(a, b, c, x if x == 1 else F(int(x * int(SHARE * 10000)), 10000)) for a, b, c, x in y] for y in s[0]]
        if min(x[3] for y in sl for x in y) <= 0: continue
        try: p = make_plan(d, name, rho, delta, sl, s[1], 2 * Q)
        except (AssertionError, ValueError): continue
        p.used = s[2]; x = solve([m / np.outer(p.scale, p.scale) for m in p.planned]); p.score = (0, x) if x is not None else (1, p.level)
        if best is None or p.score < best.score: best = p
    assert best is not None, 'no plan'; return best

# ---------- the certificate, from the new year
def ceilings(d, p):
    """upper bounds for the pairs of groups in floating point; raises if a range or a test of the plan fails"""
    A = whole(d); d.new = A; K, r0 = d.K, float(p.rho); o = 1 + r0; edge, tau = d.edges, d.tau; T, W, s2 = A.T, A.W, A.s2; out = []; tol = 1 - 1e-9; f = p.phi / WIDE
    over = lambda c, g, h, S: T[g] @ (h + r0 * np.abs(h)) + (float(c[2]) + curb(float(c[1]) * tau) * float(c[0])**2 * S) / float(c[0])
    flat = np.where((np.array([[float(x) for x in y] for y in p.lam]).max(0) > 0)[:, None], A.heat(f.T, r0 * np.abs(f).T).sum(1).T, o**2 * f**2 @ W.T); hi = np.array([[over(p.U[i, g], g, f[i], flat[i, g]) for g in range(K)] for i in range(len(f))]); lo = np.array([[over(p.U[i, g], g, -f[i], flat[i, g]) for g in range(K)] for i in range(len(f))]); ref = np.array([[float(x) for x in y] for y in p.ref]).T; tg = {k: np.array(v, float) / WIDE for k, v in p.tau.items()}
    hot = A.heat(np.array([tg[e, g] for e in (0, 1) for g in range(K)]).T, r0 * np.abs(np.array([tg[e, g] for e in (0, 1) for g in range(K)])).T).sum(1); top = np.array([[over(p.W[e, g], g, tg[e, g], hot[g, e * K + g]) for g in range(K)] for e in (0, 1)]); lam = np.array([[float(x) for x in y] for y in p.lam]); base = T.sum(1) / p.scale; grid = np.linspace(.85, 1.1, 126)
    def peak(e, g, c): return c * top[e, g] - c**2 * (lam[e] * ref[:, g]**2).sum() + (np.maximum(lam[e], 0) * np.maximum(hi[:, g] - c * ref[:, g], lo[:, g] + c * ref[:, g])**2).sum()
    d.factor = [F(round(base[g] * grid[int(np.argmin([peak(0, g, base[g] * x) + peak(1, g, base[g] * x) for x in grid]))] * 10**6), 10**6) for g in range(K)]
    for e, t in enumerate(p.tables):
        M = t / DEN[p.metric]; Ma, M2 = np.abs(M), M**2; b = np.abs(M).max(); X = np.zeros((K, K)); f0, g0 = T @ M, T @ Ma; B, E = np.abs(f0) + r0 * g0, r0 * (np.abs(f0) + (1 + r0) * g0); H = A.heat(f0.T, E.T); sq = W @ M2
        for g in range(K):
            m, th, a, l = map(float, p.gates[e, g]); assert (B[g] + (l + curb(a * tau) * th**2 * o**2 * sq[g]) / th).max() <= m * tol, 'the test of m fails'; X[g, g] = peak(e, g, float(d.factor[g]))
            for h in range(g + 1, K):
                th, z, a1, a2, ka, s, La, l = map(float, p.knobs[e, g, h]); pull = lambda v: curb(a2 * v) * th**2 / (1 - ka); push = lambda v: curb(a1 * v) * (1 + z) * th**2
                assert th * B[h].max() + 2 * b * m * o**2 * (pull(edge) * s2[h]).sum() <= La * tol and pull(tau) * o**4 * (W[g] @ M2 @ W[h]) <= s * tol, 'a range of the plan is left'
                X[g, h] = X[h, g] = T[h] @ (f0[g] + E[g]) + ((push(edge) * H[g, :, h]).sum() + (pull(edge) * H[h, :, g]).sum() + l) / th
        out.append(X)
    if p.metric == 'ap':
        for (j, g), c in p.lines.items(): h = p.shares[j] / DEN['ap']; assert h.max() <= 0 or over(c, g, h, o**2 * (W[g] @ h**2)) <= -1e-9 * T[g].sum(), 'the test of a flagged share fails'
    return out
def certify(d, p):
    C = [x / np.outer(p.scale, p.scale) + 1e-9 for x in ceilings(d, p)]; x = solve(C); assert x is not None, 'no certificate'
    t0, t1 = p.ts; bound = F(ceil((float(t0) + x * float(t1 - t0) + 1e-4) * 1000), 1000); x = (bound - t0) / (t1 - t0); assert 0 <= x <= 1, 'no certificate'; cert = factor([[[F(ceil((v + 1e-9) * 2**48), 2**48) for v in y] for y in M] for M in C], x); assert cert, 'no exact certificate'; return bound, x, cert

# ---------- files
line = lambda v: ' '.join(map(str, v))
def write_plan(path, d, p):
    K = p.K; used = p.used if p.metric == 'ap' else (Q, Q); m = len(p.phi)
    open(path, 'w').write('\n'.join([line([int(p.metric == 'ap'), K, Q, p.delta, len(d.edges) - 1, d.exact_top, p.rho.numerator, p.rho.denominator, DEN[p.metric], DEN['ap'], *p.ts, *used, m, WIDE, LAMBDA]), line(d.exact)] + ([line(x) for s in p.slopes for x in s] if p.metric == 'ap' else []) + [line(p.knobs[e, g, h]) for e in (0, 1) for g in range(K) for h in range(g + 1, K)] + [line(p.gates[e, g]) for e in (0, 1) for g in range(K)] + ([line(p.lines[j, g]) for j in range(2 * Q) for g in range(K)] if p.metric == 'ap' else [])
        + [line(x) for x in p.phi.tolist()] + [line([int(v * LAMBDA) for v in x]) for x in p.lam] + [line(x) for x in p.ref] + [line(p.U[i, g]) for i in range(m) for g in range(K)] + [line(p.W[e, g]) for e in (0, 1) for g in range(K)]) + '\n')
def write_sample(path, d, p, x, cert):
    s = [F(int(v)) for v in p.scale]; K = d.K; L, _, dd = cert; out = [str(x)] + [line([L[i][j] * s[i] for j in range(K)]) for i in range(K)] + [line(dd), line(d.factor)]
    for g in range(K):
        rows = np.flatnonzero(d.g == g)
        for c in range(len(d.edges)): r = rows[d.cl[rows] == c]; X = d.X[r]; code = (X.indices + 2 * R * X.data.astype(np.int64)).tolist(); ptr = X.indptr.tolist(); out.append(str(len(r))); out.extend(line([b - a] + code[a:b]) for a, b in zip(ptr[:-1], ptr[1:]))
    open(path, 'w').write('\n'.join(out) + '\n')
def run(old, new, name, sets, rho=F(0), logC=0, delta=F(1, 20), tau=rc.TAU, keep=True, folder='results/design_', plan_only=False):
    t0 = time.time(); delta = delta / 10**logC; base = f"{folder}{new}_{name}_{sets.replace(':', '_')}" + (f'_w{rho.numerator}-{rho.denominator}' if rho else '') + (f'_c{logC}' if logC else '') + (f'_t{tau}' if tau != rc.TAU else '')
    out = dict(old=old, tag=new, metric=name, sets=sets, tau=tau, rho=str(rho), logC=logC, delta=str(delta), planned=None, bound=None, file=None, note='')
    try:
        o = rc.open_data(old, sets, 1, rho, tau); p = plan_all(o, name, rho, delta); out.update(planned=round(float(p.level), 4), squares=len(p.phi), second=round(float(p.second), 4))
        if plan_only: out['seconds'] = round(time.time() - t0); return out
        d = rc.open_data(new, sets, 1, rho, tau); d.part[:] = 1; out.update(groups=d.K, households=int((d.g >= 0).sum()), kept=round(float(d.kept), 5), sample=round(float(rc.true_max(d, name, parts=(1,))), 4)); bound, x, cert = certify(d, p); out['bound'] = float(bound)
        if keep: write_plan(base + '_plan.txt', d, p); write_sample(base + '_sample.txt', d, p, x, cert); out['file'] = base
    except (AssertionError, ValueError) as err: out['note'] = str(err) or 'no certificate'
    out['seconds'] = round(time.time() - t0); return out
if __name__ == '__main__':
    a = sys.argv[1:]; print(run(*a[:4], F(a[4]) if len(a) > 4 else F(0), int(a[5]) if len(a) > 5 else 0, F(a[6]) if len(a) > 6 else F(1, 20), int(a[7]) if len(a) > 7 else rc.TAU), flush=True)
