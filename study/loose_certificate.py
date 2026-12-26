"""Certificates for samples whose households are drawn in bunches of at most D, with any dependence inside a bunch: a systematic sample with a random start for every run
of at most D sampled households, a sample of small areas, or both. D = 1 is design_certificate.py. Every error exp(-l) becomes exp(-l / D), so the plan asks for l about D times as
large; the statements about the sample and the files are the same. lean/CheckLoose.lean decides exactly.
Usage: loose_certificate.py OLD NEW auroc|ap regions|divisions|large:N [D] [a/b] [delta] [TAU]"""
import sys, time
from fractions import Fraction as F
from math import ceil, exp, log
import numpy as np
import robust_certificate as rc, design_certificate as dc
from robust_certificate import Q, R, SD, ZE, DEN, up, down, tune, knob, ap_tables, auroc_tables
from variance_certificate import curb, solve
from design_certificate import ENDS, DRIFT, WIDE, LAMBDA, REST, BOX, SHARE, Plan, reach, mirror, whole
BASE = F(3678794412, 10**10)
def root(D):
    """a fraction r with r^D >= BASE, a little above exp(-1/D)"""
    r = F(ceil(exp(-1 / D) * 10**12) + 1, 10**12) if D > 1 else BASE
    while r**D < BASE: r += F(1, 10**12)
    return r
def make_plan(d, name, rho, delta, D=1, slopes=None, vals=None, extra=0):
    """everything that is fixed before the new year is read; d is the earlier year"""
    p = Plan(); O = d.old; p.D = D; step = root(D); r_ = float(step); K, edge, top, tau = d.K, d.edges, d.exact_top, d.tau; p.rho, p.delta, p.K, p.metric, p.slopes, p.vals, p.ts = rho, delta, K, name, slopes, vals, ENDS[name]; p.tables = auroc_tables(p.ts) if name == 'auroc' else ap_tables(slopes, vals, p.ts); r0 = float(rho); o = 1 + r0; grow = 1 + DRIFT; two = 2**.5; dl = float(delta)
    tests = 2 * K + extra * K; L0 = ceil(D * log(tests / (REST * dl))); LU = D * log(60 * K / (BOX * dl)); LS = D * np.arange(int(log(1 / dl)) + 2, int(log(1 / dl)) + 27); jobs = []; p.knobs, p.gates, p.lines, p.U, p.W = {}, {}, {}, {}, {}; mass = O.T
    p.phi, p.lam = mirror(p.tables, name, d, O, LU); m = len(p.phi); f = p.phi / WIDE; good = [i for i in range(m) if max(p.lam[0][i], p.lam[1][i]) > 0]; p.ref = [[F(int(x), 1) for x in np.rint(row)] for row in mass @ f.T]; p.tau, p.B = {}, {}
    lamp = np.array([[max(float(x), 0) for x in y] for y in p.lam]); V = O.heat(f.T, r0 * np.abs(f).T).sum(1).T; share = lamp.sum(0)[:, None] * V; share = share / share.sum(0)    # a square gets a part of the error probability in proportion to its size
    for i in range(m):
        for g in range(K): l = min(ceil(D * log(2 * K / (BOX * dl * max(share[i, g], 1e-30)))), 60 * D) if i in good else 99 * D; th = down(float(reach(l, V[i, g] * grow, tau)[0])) if i in good else down(.1 / tau); p.U[i, g] = (th, th, l)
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
                S = o**4 * float(W[g] @ M2 @ W[h]); Dh = o**2 * D0[h]; fh = ft[h].max(); E, tt = tune(H0[g, :, h] * 1.02, H0[h, :, g] * 1.02, S, Dh, mm[g], fh, bf, tau, edge); Wt = float(mass[g] @ M @ mass[h]) + (2 * r0 + r0**2) * float(mass[g] @ Ma @ mass[h]); w = mass[g], mass[h]; Mt = (w[0][:R].sum() * w[1][R:].sum() + w[0][R:].sum() * w[1][:R].sum()) / 2 if name == 'auroc' else (w[0][:R].sum() * w[1].sum() + w[0].sum() * w[1][:R].sum()) / 2
                x = ((E[None] + LS[:, None, None]) / tt).reshape(len(LS), -1); j = x.argmin(1); jobs.append((e, g, h, Wt, x.min(1), Mt, [(float(tt[a // 5, 0]), float(ZE[a % 5])) for a in j], (mm[g], fh, b, S, Dh, top)))
            tg = np.array(p.tau[e, g], float) / WIDE; hot = O.heat(tg[:, None], r0 * np.abs(tg)[:, None])[g].sum(); tw, cost = reach(LS, hot, float(p.B[e, g]) * tau); err = np.array([(p.U[i, g][2] + curb(float(p.U[i, g][0]) * tau) * float(p.U[i, g][0])**2 * V[i, g]) / float(p.U[i, g][0]) if lamp[e, i] else 0. for i in range(m)]) + r0 * (np.abs(f) @ mass[g])
            z = f @ mass[g]; second = (lamp[e] * (1.2 * err)**2).sum(); Wt = float((np.array([float(x) for x in p.lam[e]]) * z**2).sum()) + r0 * float(mass[g] @ np.abs(tg)) + second; jobs.append((e, g, g, Wt, cost, Mg, tw, None)); p.second = max(getattr(p, 'second', 0), second / Mg)
    used = tests * r_**L0 + 2 * sum(r_**c[2] for c in p.U.values()); W, E, M = np.array([j[3] for j in jobs]), np.array([j[4] for j in jobs]), np.array([j[5] for j in jobs]); t = np.array([float(p.ts[j[0]]) for j in jobs]); budget = dl * .999 - used; assert np.isfinite(E).any(1).all(), 'no constants for some pair'
    def choose(lev): ok = W[:, None] + E <= ((lev - t) * M)[:, None]; return np.where(ok.any(1), len(LS) - 1 - ok[:, ::-1].argmax(1), -1)
    lo, hi = -1., 500.
    for _ in range(50): mid = (lo + hi) / 2; c = choose(mid); fine = (c >= 0).all() and (r_**LS[c].astype(float)).sum() <= budget; lo, hi = (lo, mid) if fine else (mid, hi)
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
def plan_all(d, name, rho, delta, D=1):
    """for average precision the smallest c is also chosen by the planned level"""
    d.old = whole(d)
    if name == 'auroc': return make_plan(d, name, rho, delta, D)
    d.pilot = d.old; keep, rc.PILOT = rc.PILOT, .5; best = None        # with this value the slopes are planned for a second sample of the same size
    try: S = [rc.slopes_for(d, c, 1000 * (delta / 1000)**D, rho, d.K) for c in (.03, .06, .1, .2)]
    finally: rc.PILOT = keep
    for s in S:
        if s is None: continue
        sl = [[(a, b, c, x if x == 1 else F(int(x * int(SHARE * 10000)), 10000)) for a, b, c, x in y] for y in s[0]]
        if min(x[3] for y in sl for x in y) <= 0: continue
        try: p = make_plan(d, name, rho, delta, D, sl, s[1], 2 * Q)
        except (AssertionError, ValueError): continue
        p.used = s[2]; x = solve([m / np.outer(p.scale, p.scale) for m in p.planned]); p.score = (0, x) if x is not None else (1, p.level)
        if best is None or p.score < best.score: best = p
    assert best is not None, 'no plan'; return best

def run(old, new, name, sets, D=1, rho=F(0), delta=F(1, 20), tau=rc.TAU, keep=True, folder='results/loose_', plan_only=False):
    t0 = time.time(); base = f"{folder}{new}_{name}_{sets.replace(':', '_')}_d{D}" + (f'_w{rho.numerator}-{rho.denominator}' if rho else '') + (f'_t{tau}' if tau != rc.TAU else '')
    out = dict(old=old, tag=new, metric=name, sets=sets, tau=tau, rho=str(rho), D=D, delta=str(delta), planned=None, bound=None, file=None, note='')
    try:
        o = rc.open_data(old, sets, 1, rho, tau); p = plan_all(o, name, rho, delta, D); out.update(planned=round(float(p.level), 4), squares=len(p.phi), second=round(float(p.second), 4))
        if plan_only: return out
        d = rc.open_data(new, sets, 1, rho, tau); d.part[:] = 1; out.update(groups=d.K, households=int((d.g >= 0).sum()), kept=round(float(d.kept), 6), sample=round(float(rc.true_max(d, name, parts=(1,))), 4)); bound, x, cert = dc.certify(d, p); out['bound'] = float(bound)
        if keep: dc.write_plan(base + '_plan.txt', d, p); dc.write_sample(base + '_sample.txt', d, p, x, cert); open(base + '_bunch.txt', 'w').write(f'{D} {root(D)} {delta}\n'); out['file'] = base
    except (AssertionError, ValueError) as err: out['note'] = str(err) or 'no certificate'
    out['seconds'] = round(time.time() - t0); return out
if __name__ == '__main__':
    a = sys.argv[1:]; print(run(*a[:4], int(a[4]) if len(a) > 4 else 1, F(a[5]) if len(a) > 5 else F(0), F(a[6]) if len(a) > 6 else F(1, 20), int(a[7]) if len(a) > 7 else rc.TAU), flush=True)
