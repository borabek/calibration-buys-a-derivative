"""Certificates for populations whose error comes from the variance. Naive Bayes against gradient boosting, 2019 survey, one adult
per household. Not registered. The plan (all constants, the split of the error probability) uses 2018 data and the 2019 group sizes only.
Usage: variance_certificate.py [seed of the draw of adults and halves]"""
import sys, time
from fractions import Fraction as F
from math import ceil
import numpy as np, pandas as pd
from exact_certificate import multipliers
from population_certificate import REGIONS, DIVISIONS, index
RHO = F(3678794412, 10**10); LS = np.array([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 20, 25, 30]); ZE = [F(1, 25), F(2, 25), F(3, 20), F(3, 10)]
fr, LL, ze = np.meshgrid(np.geomspace(.01, .9, 50), LS.astype(float), [float(v) for v in ZE], indexing='ij'); up = lambda x, m: F(ceil(x * m), m)
curb = lambda a: (F(1, 2) if isinstance(a, F) else .5) + a / 3 + a * a / (4 * (1 - a))

def kernels(q):
    """per kind (level of A, level of B): lead of a positive over a negative; halves as floats"""
    v = np.arange(q); c = (v[:, None] > v[None]) + .5 * (v[:, None] == v[None]); A, B = [w.ravel() for w in np.meshgrid(v, v, indexing='ij')]; return c[B[:, None], B[None]] - c[A[:, None], A[None]]
def moments(u, v, k, t):
    """u, v = (positives, negatives) by kind, as shares: mean, the two mean squares, the mean square over pairs"""
    kt = k - t; hp, hn = kt @ v[1], v[0] @ kt; gp, gn = kt @ u[1], u[0] @ kt; k2 = kt**2; return u[0] @ hp + u[1] @ hn, u[0] @ hp**2 + u[1] @ hn**2, v[0] @ gp**2 + v[1] @ gn**2, u[0] @ (k2 @ v[1]) + v[0] @ (k2 @ u[1])

def tune(V1, V2, K2, n, m, b):
    """for each l the best theta and zeta in floating point: predicted error, theta, zeta index, beta, s"""
    s = 1.3 * K2 + .02; th = fr * min(n, m) / b; a2 = th * b / m; c2 = curb(a2); be = c2 * th**2 / m; ok = np.ones(th.shape, bool)
    for _ in range(12): a1 = (th * b + 2 * be * b * b) / n; ok &= a1 < .95; c1 = curb(np.minimum(a1, .95)); ka = 4 * c1 * be * (1 + 1 / ze) * s / n; ok &= ka < .95; be = c2 * th**2 / m / (1 - np.minimum(ka, .95))
    r = np.where(ok, (c1 * (1 + ze) * th**2 / n * V1 + be * V2 + LL) / th, 9.).transpose(1, 0, 2).reshape(len(LS), -1); i = r.argmin(1); g = lambda v: v.transpose(1, 0, 2).reshape(len(LS), -1)[np.arange(len(LS)), i]; return g_min(r, i), g(th), i % len(ZE), g(be), s
g_min = lambda r, i: r[np.arange(len(r)), i]
def dial(th, z, be, s, l, n, m, b):
    """the constants as fractions that satisfy every condition exactly"""
    th, s, z = F(max(1, round(th))), up(s, 1000), ZE[z]; a2 = up(th * b / m, 4096); c2 = curb(a2); be = up(F(be), 256)
    for _ in range(200):
        a1 = up((th * b + 2 * be * b * b) / n, 4096); c1 = curb(a1); ka = up(4 * c1 * be * (1 + 1 / z) * s / n, 4096)
        if a1 < 1 and ka < 1 and c2 * th * th <= be * (1 - ka) * m: return [th, z, a1, a2, up(c1 * (1 + z) * th * th / n, 256), be, ka, s, int(l)]
        be = up(be * F(1001, 1000), 256)
    raise ValueError('no constants')

def make_plan(P, sizes, ts, delta, k):
    """P[g] = predicted shares (positives, negatives) by kind; sizes[g] = two halves. Returns constants by (end point, g, h), g <= h"""
    K = len(P); jobs = []
    for e, t in enumerate(ts):
        for g in range(K):
            for h in range(g, K):
                n, m = (sum(sizes[g]), sum(sizes[h])) if g != h else sizes[g]; W, V1, V2, K2 = moments(P[g], P[h], k, float(t)); M = P[g][0].sum() * P[h][1].sum() + P[g][1].sum() * P[h][0].sum(); jobs.append((e, g, h, n, m, 1 + abs(t), W, M, tune(V1, V2, K2, n, m, float(1 + abs(t)))))
    E = np.array([j[8][0] for j in jobs]); W, M, T = np.array([j[6] for j in jobs]), np.array([j[7] for j in jobs]), np.array([float(ts[j[0]]) for j in jobs])
    def choose(lev): ok = W[:, None] + E <= ((lev - T) * M)[:, None]; return np.where(ok.any(1), len(LS) - 1 - ok[:, ::-1].argmax(1), -1)      # largest l with a predicted bound below lev
    lo, hi = -1., 2.
    for _ in range(40): mid = (lo + hi) / 2; c = choose(mid); good = (c >= 0).all() and sum(float(RHO)**int(LS[i]) for i in c) <= float(delta) * .999; lo, hi = (lo, mid) if good else (mid, hi)
    c = choose(hi); return {(e, g, h): dial(x[1][i], x[2][i], x[3][i], x[4], LS[i], n, m, b) for (e, g, h, n, m, b, _, _, x), i in zip(jobs, c)}, hi

def ceilings(T, sizes, ts, plan, k2):
    """exact upper bounds; T[g][half] = (positives, negatives) by kind, integers; k2 = twice the lead, integers"""
    K = len(T); W = [T[g][0] + T[g][1] for g in range(K)]; kk = k2 * k2; sets = {(g, 'w'): W[g] for g in range(K)} | {(g, c): T[g][c] for g in range(K) for c in (0, 1)}
    D = {s: (v, np.array([k2 @ v[1], v[0] @ k2]), np.array([kk @ v[1], v[0] @ kk]), v.sum(1)) for s, v in sets.items()}; R = [[[None] * K for _ in range(K)] for _ in ts]
    for (e, g, h), (th, z, a1, a2, al, be, ka, s, l) in plan.items():
        u, v = (D[g, 'w'], D[h, 'w']) if g != h else (D[g, 0], D[g, 1]); n, m = int(u[3].sum()), int(v[3].sum()); t = ts[e]; p, q = t.numerator, t.denominator    # 2 q (lead - t) is an integer
        hv = (q * v[1] - 2 * p * v[3][::-1, None]).astype(object); hu = (q * u[1] - 2 * p * u[3][::-1, None]).astype(object); d = 2 * q; sq = int((u[0].astype(object) * (q * q * v[2] - 4 * p * q * v[1] + 4 * p * p * v[3][::-1, None]).astype(object)).sum())
        if F(sq, d * d * n * m) > s: raise ValueError('mean square above the plan')
        x = F(int((u[0] * hv).sum()), d * n * m) + (al * F(int((u[0] * hv**2).sum()), d * d * m * m * n) + be * F(int((v[0] * hu**2).sum()), d * d * n * n * m) + l) / th; R[e][g][h] = R[e][h][g] = x
    return R

def solve(R, steps=16):
    """smallest r in [0, 1] with -((1-r) R0 + r R1) = S + N, or None"""
    A, B = [np.array([[float(v) for v in r] for r in M]) for M in R]; ok = lambda r: (lambda z: multipliers(-z / np.abs(z).max())[1] <= 1e-6)(-(1 - r) * A - r * B); lo, hi = 0., 1.
    if not ok(1.): return None
    for _ in range(steps): mid = (lo + hi) / 2; lo, hi = (lo, mid) if ok(mid) else (mid, hi)
    return hi
def factor(R, r):
    K = len(R[0]); Q = [[-((1 - r) * R[0][i][j] + r * R[1][i][j]) for j in range(K)] for i in range(K)]; z = np.array([[float(v) for v in q] for q in Q]); c = np.abs(z).max(); M, s = multipliers(-z / c)
    if s > 0: return None
    e, V = np.linalg.eigh(z / c - M + s / 2); G = ((V * np.maximum(e, 0)) @ V.T + 1e-9 * np.eye(K)) * c; A = [[F(round(float(G[max(i, j), min(i, j)]) * 2**44), 2**44) for j in range(K)] for i in range(K)]; N = [[Q[i][j] - A[i][j] for j in range(K)] for i in range(K)]
    if min(min(x) for x in N) < 0: return None
    L = [[F(0)] * K for _ in range(K)]; d = [F(0)] * K
    for q in range(K):
        d[q] = A[q][q]
        if d[q] <= 0: return None
        for i in range(q, K): L[i][q] = A[i][q] / d[q]
        for i in range(q + 1, K):
            for j in range(q + 1, K): A[i][j] -= L[i][q] * d[q] * L[j][q]
    return L, N, d
def write(base, q, sizes, ts, delta, plan, T, r, cert):
    K = len(T); line = lambda v: ' '.join(map(str, v)); open(base + '_plan.txt', 'w').write('\n'.join([line([K, q, delta, *ts])] + [line(s) for s in sizes] + [line(plan[e, g, h]) for e in (0, 1) for g in range(K) for h in range(g, K)]) + '\n')
    open(base + '_sample.txt', 'w').write('\n'.join([str(r)] + [line(T[g][c][o]) for g in range(K) for c in (0, 1) for o in (0, 1)] + [line(v) for M in (cert[0], cert[1], [cert[2]]) for v in M]) + '\n')

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0; t0 = time.time(); q = 12; ts = (F(-2, 25), F(0)); delta = F(1, 20); old = np.load('data/scores_50000.npz'); new = np.load('data/s2_2019_50000.npz'); st = new['state']
    H = pd.read_pickle('data/households_2019.pkl'); assert (H.ST.to_numpy() == st).all(); rng = np.random.default_rng(seed); o = rng.permutation(len(st)); keep = o[np.unique(H.hh.to_numpy()[o], return_index=True)[1]]; half = np.random.default_rng(seed + 100).permutation(len(keep)) % 2
    def kind(d, i):
        lev = [np.searchsorted(np.unique(np.quantile(old[m][old['part'] == 2], np.linspace(0, 1, q + 1)[1:-1])), d[m][i], side='right') for m in ('boosting|global', 'naive-bayes|global')]; return lev[0] * q + lev[1]
    i18 = np.flatnonzero(old['part'] >= 2); z18, z19 = kind(old, i18), kind(new, keep); y18, y19 = old['y'][i18].astype(int), new['y'][keep].astype(int); k = kernels(q); k2 = np.rint(2 * k).astype(np.int64)
    for name, idx in (('regions', index(REGIONS)), ('divisions', index(DIVISIONS)), ('states', {int(s): i for i, s in enumerate(np.unique(st))})):
        K = max(idx.values()) + 1; P = np.zeros((K, 2, q * q)); np.add.at(P, (np.array([idx[int(s)] for s in old['state'][i18]]), 1 - y18, z18), 1); P /= P.sum((1, 2), keepdims=True)
        T = np.zeros((K, 2, 2, q * q), np.int64); np.add.at(T, (np.array([idx[int(s)] for s in st[keep]]), half, 1 - y19, z19), 1); sizes = [tuple(int(v) for v in T[g].sum((1, 2))) for g in range(K)]
        plan, level = make_plan(P, sizes, ts, delta, k); R = ceilings(T, sizes, ts, plan, k2); r = solve(R); assert r is not None, 'no certificate'
        bound = F(ceil((float((1 - r) * float(ts[0]) + r * float(ts[1])) + 2e-4) * 1000), 1000); x = (bound - ts[0]) / (ts[1] - ts[0]); cert = factor(R, x); assert cert, 'no exact certificate'
        print(f'{name}: {K} groups of {min(map(sum, sizes))} to {max(map(sum, sizes))}; level planned from 2018 {level:.4f}; l from {min(p[8] for p in plan.values())} to {max(p[8] for p in plan.values())}; certified bound {float(bound)}', flush=True)
        if seed == 0: write(f'results/variance_{name}', q, sizes, ts, delta, plan, T, x, cert)
    print(f'{time.time() - t0:.0f}s')
