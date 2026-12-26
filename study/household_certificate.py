"""Certificates for populations from a sample of households: every adult of a drawn household is used. Naive Bayes against gradient
boosting, 2019 survey. Not registered; the cap on household size for the states was chosen after the 2019 results had been seen.
The plan (all constants, the split of the error probability) uses 2018 data and the 2019 numbers of households only.
Usage: household_certificate.py regions|divisions|states cap person|household [seed of the halves]
person: every adult has weight 1, the population is all adults in households up to the cap; household: weight 1 / size, a random adult
of a random household. The search runs in floating point with a margin; lean/CheckHousehold.lean decides exactly."""
import sys, time
from fractions import Fraction as F
from math import ceil, lcm
import numpy as np, pandas as pd, scipy.sparse as sp
from population_certificate import REGIONS, DIVISIONS, index
from variance_certificate import kernels, curb, solve, factor
RHO = F(3678794412, 10**10); up = lambda x, m: F(ceil(x * m), m)
LS = np.array([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 20, 25, 30]); ZE = [F(1, 50), F(1, 25), F(2, 25), F(3, 20), F(3, 10)]; L0 = 10
fr, ze, LL = np.meshgrid(np.geomspace(.004, .9, 60), [float(v) for v in ZE], LS.astype(float), indexing='ij')

def split(state):
    """the split of the 2018 adults, as in prepare.py"""
    rng = np.random.default_rng(20261223); part = np.empty(len(state), np.int8)
    for s in np.unique(state):
        i = rng.permutation(np.flatnonzero(state == s)); c = np.round(len(i) * np.array([.30, .60, .75])).astype(int)
        for k, block in enumerate(np.split(i, c)): part[block] = k
    return part

class Unit:
    """weights by household size j = 1..c, in units in which the largest household has size top (1 for household weights)"""
    def __init__(s, c, mode): s.c = c; s.j = np.arange(1, c + 1.); s.w = 1 / s.j if mode == 'household' else np.ones(c); s.size = s.w * s.j; s.top = float(s.size.max()); s.scale = lcm(*range(1, c + 1)) if mode == 'household' else 1
def margins(k, t):
    """margin of the pair (u, v) at t for kinds with outcome, positives first"""
    r = len(k); K = np.zeros((2 * r, 2 * r)); K[:r, r:] = k - t; K[r:, :r] = (k - t).T; return K

def tune(m1, m2, S, D, N, M, b, m, f, U):
    """predicted error by l with the best theta and zeta: m1, m2 = mean squares by household size, f = largest flow"""
    th = fr * min(N, M) / b; a2 = th * m / M; ok = a2 * U.top < .97; a2 = np.minimum(a2, .97 / U.top); ka = np.zeros_like(th); c2 = curb(a2 * U.top)
    for _ in range(30):
        eb = c2 * th**2 / ((1 - ka) * M); La = th * f + 2 * b * m * eb * D; a1 = La / N; ok &= a1 * U.top < .95; a1 = np.minimum(a1, .95 / U.top); last = ka; ka = 2e-3 + 4.12 * curb(a1 * U.top) * (1 + 1 / ze) * eb * S / N; ok &= ka < .8; ka = np.minimum(ka, .8)
    ok &= ka - last < 1e-3
    e = (1 + ze) * th**2 / N * sum(curb(a1 * s) * v for s, v in zip(U.size, m1)) + th**2 / ((1 - ka) * M) * sum(curb(a2 * s) * v for s, v in zip(U.size, m2)) + LL
    r = np.where(ok, e / th, 9.).reshape(-1, len(LS)); i = r.argmin(0); g = lambda v: v.reshape(-1, len(LS))[i, np.arange(len(LS))]; return g(r), g(th), i % len(ZE)
def knob(th, z, l, S, D, N, M, b, m, f, U):
    """constants as fractions that satisfy every condition of the plan exactly"""
    q = 2**16; th, z, S, D, f, top, m = up(th, 16), ZE[z], up(S, 4096), up(D, 4096), up(f, 4096), F(U.top), F(m); a2 = up(th * m / M, q); ka = F(0)
    for _ in range(400):
        eb = curb(a2 * top) * th * th / ((1 - ka) * M); La = up(th * f + 2 * b * m * eb * D, 64); a1 = up(La / N, q); s = up(eb * S, 4096); new = up(4 * curb(a1 * top) * (1 + 1 / z) * s / N, 4096)
        if a1 * top >= 1 or new >= 1: break
        if new <= ka: return [th, z, a1, a2, ka, s, La, int(l)]
        ka = max(new, ka + F(1, 4096))
    raise ValueError('no constants')
def gate(q, V, N, b, U, slack):
    """test of the bound m: q, V = predicted mean and mean square against each kind"""
    th = np.geomspace(.002, .9, 300) * N / (b * U.top); m = (q[:, None] + (L0 + curb(th * b * U.top / N) * th**2 / N * V[:, None]) / th).max(0); i = m.argmin(); th = up(th[i], 16); return [up(m[i] + slack, 4096), th, up(th * F(b) / N, 2**16), L0]

def shares(n, g, K, c):
    """share of each household size in each group"""
    s = np.zeros((K, c)); np.add.at(s, (g, n - 1), 1); return s / s.sum(1, keepdims=True)
def predict(X, n, g, share, K, U, kt):
    """moments of the 2018 households from the scored adults: n = full size of the household, X = scored members by kind"""
    R = X.shape[1]; mean = np.zeros((K, U.c, R)); sq = np.zeros((K, U.c, K)); cells = [[np.flatnonzero((g == i) & (n == h)) for h in range(1, U.c + 1)] for i in range(K)]
    for i in range(K):
        for h in range(U.c):
            v = np.asarray(X[cells[i][h]].sum(0)).ravel(); mean[i, h] = v / max(v.sum(), 1)
    T = np.einsum('gh,ghz->gz', share * U.size, mean); W = np.einsum('gh,ghz->gz', share * U.size**2, mean); H = kt @ T.T
    for i in range(K):
        for h in range(U.c):
            one, two = mean[i, h] @ H**2, 0.
            if h: x = X[cells[i][h]]; s = np.asarray(x.sum(1)).ravel(); two = (np.asarray(x @ H)**2 - np.asarray(x @ H**2)).sum(0) / max((s * (s - 1)).sum(), 1)
            sq[i, h] = share[i, h] * U.w[h]**2 * (U.j[h] * one + U.j[h] * h * two)
    return T, W, H, sq, share @ U.size**2
def make_plan(P, sizes, ts, delta, U):
    """P[e] = prediction at end point e; sizes[g] = numbers of households in the two halves"""
    K = len(sizes); N = np.array([sum(s) for s in sizes]); jobs = []; gates = {}
    for e, t in enumerate(ts):
        T, W, H, sq, D2, kt = P[e]; b = 1 + abs(t); V = kt**2 @ W.T; mass = np.array([[T[i][:len(kt) // 2].sum() * T[j][len(kt) // 2:].sum() + T[i][len(kt) // 2:].sum() * T[j][:len(kt) // 2].sum() for j in range(K)] for i in range(K)])
        for g in range(K): gates[e, g] = gate(np.abs(H[:, g]), V[:, g], int(N[g]), b, U, .02 + 2 * U.top**.5 / N[g]**.5)
        for g in range(K):
            for h in range(g, K):
                n, m = (int(N[g]), int(N[h])) if g != h else sizes[g]; S = float(W[g] @ kt**2 @ W[h]) * (1.12 + 6 / min(n, m)**.5) + .01; D = min(D2[h] * 1.02 + 6 * U.top**.5 * (U.top > 1) / m**.5, U.top**2); f = float(np.abs(H[:, h]).max()) + .02 + 2.1 * U.top**.5 / m**.5
                a = (S, D, n, m, b, gates[e, g][0], f, U); jobs.append((e, g, h, float(T[g] @ H[:, h]), mass[g, h], a, tune(sq[g][:, h], sq[h][:, g], S, D, n, m, float(b), float(a[5]), f, U)))
    E = np.array([j[6][0] for j in jobs]); mean, M, T = np.array([j[3] for j in jobs]), np.array([j[4] for j in jobs]), np.array([float(ts[j[0]]) for j in jobs]); budget = float(delta) * .999 - 2 * K * float(RHO)**L0
    def choose(lev): ok = mean[:, None] + E <= ((lev - T) * M)[:, None]; return np.where(ok.any(1), len(LS) - 1 - ok[:, ::-1].argmax(1), -1)
    lo, hi = -1., 2.
    for _ in range(40): mid = (lo + hi) / 2; c = choose(mid); good = (c >= 0).all() and (float(RHO)**LS[c]).sum() <= budget; lo, hi = (lo, mid) if good else (mid, hi)
    return {(e, g, h): knob(x[1][i], x[2][i], LS[i], *a) for (e, g, h, _, _, a, x), i in zip(jobs, choose(hi))}, gates, hi

def ceilings(X, n, rows, ts, knobs, gates, U, k):
    """upper bounds from the sample in floating point; raises if a range of the plan is left"""
    K = len(rows); R = [np.zeros((K, K)) for _ in ts]; whole = [np.concatenate(r) for r in rows]; sum_ = lambda x, w: np.asarray(X[x].T @ w[n[x] - 1]).ravel()
    for e, t in enumerate(ts):
        kt = margins(k, float(t)); b = 1 + abs(float(t)); sets = [(whole[g],) + tuple(rows[g]) for g in range(K)]
        T = np.array([[sum_(x, U.w) / len(x) for x in s] for s in sets]); W = np.array([[sum_(x, U.w * U.size) / len(x) for x in s] for s in sets]); H = np.einsum('uv,gpv->gpu', kt, T)
        def heat(x, F): v = np.asarray(X[x] @ F)**2; return np.array([v[n[x] == h + 1].sum(0) * U.w[h]**2 for h in range(U.c)]) / len(x)
        big = [heat(whole[g], H[:, 0].T) for g in range(K)]; share = lambda x: np.bincount(n[x], minlength=U.c + 1)[1:] / len(x)
        for g in range(K):
            m, th, a, l = [float(v) for v in gates[e, g]]; V = kt**2 @ W[g, 0]; assert (np.abs(H[g, 0]) + (l + curb(a * U.top) * th**2 / len(whole[g]) * V) / th).max() <= m - 1e-9, 'the test of m fails'
            for h in range(g, K):
                th, z, a1, a2, ka, s, La, l = [float(v) for v in knobs[e, g, h]]; pg, ph = (0, 0) if g != h else (1, 2); x, y = sets[g][pg], sets[h][ph]; h1, h2 = (big[g][:, h], big[h][:, g]) if g != h else (heat(x, H[h, ph]), heat(y, H[g, pg])); N, M = len(x), len(y)
                pull = lambda v: curb(a2 * v) * th**2 / ((1 - ka) * M); push = lambda v: curb(a1 * v) * (1 + z) * th**2 / N
                assert th * np.abs(H[h, ph]).max() + 2 * b * m * (pull(U.size) * U.size**2 * share(y)).sum() <= La - 1e-9 and pull(U.top) * (W[g, pg] @ kt**2 @ W[h, ph]) <= s - 1e-9, 'a range of the plan is left'
                R[e][g, h] = R[e][h, g] = T[g, pg] @ H[h, ph] + ((push(U.size) * h1).sum() + (pull(U.size) * h2).sum() + l) / th
    return R
def patterns(z, hh, n, side, g, K, c):
    """lines of the sample file: by group, half and size the number of patterns, then count and members of each"""
    out = []; o = np.lexsort((z, hh)); start = np.concatenate([[0], np.cumsum(n)[:-1]]); z = z[o]
    for i in range(K):
        for s in (0, 1):
            out.append('0')
            for h in range(1, c + 1):
                x = np.flatnonzero((g == i) & (side == s) & (n == h))
                if len(x) == 0: out.append('0'); continue
                u, m = np.unique(z[start[x][:, None] + np.arange(h)], axis=0, return_counts=True); out.append(str(len(u))); out += [' '.join(map(str, [a, *r])) for a, r in zip(m.tolist(), u.tolist())]
    return out
def write(base, q, delta, U, ts, sizes, knobs, gates, r, cert, sample):
    """converts to the whole-number weights scale * w and writes plan and sample"""
    K, s = len(sizes), U.scale; line = lambda v: ' '.join(map(str, v)); top = round(U.top * s)
    k = [[t / s**2, z, a1 / s, a2 / s, ka, sq, La / s, l] for (t, z, a1, a2, ka, sq, La, l) in (knobs[e, g, h] for e in (0, 1) for g in range(K) for h in range(g, K))]; c = [[m * s, t / s, a / s, l] for (m, t, a, l) in (gates[e, g] for e in (0, 1) for g in range(K))]
    open(base + '_plan.txt', 'w').write('\n'.join([line([K, q, delta, U.c, top]), line([v for t in ts for v in (t.numerator, t.denominator)]), line([0] + [round(w * s) for w in U.w])] + [line(v) for v in sizes + k + c]) + '\n')
    L, d = cert; open(base + '_sample.txt', 'w').write('\n'.join([str(r)] + [line(v) for v in L] + [line([v * s * s for v in d])] + sample) + '\n')

if __name__ == '__main__':
    name, c, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3]; seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0; t0 = time.time(); q = 12; r = q * q; ts = (F(-2, 25), F(0)); delta = F(1, 20); U = Unit(c, mode); k = kernels(q)
    old = np.load('data/scores_50000.npz'); new = np.load('data/s2_2019_50000.npz'); H19 = pd.read_pickle('data/households_2019.pkl'); assert (H19.ST.to_numpy() == new['state']).all(); state18 = pd.read_pickle('data/adults.pkl').ST.to_numpy(); hh18 = np.load('data/households_2018.npy'); scored = split(state18) >= 2; assert (state18[scored] == old['state']).all()
    def kind(d):
        lev = [np.searchsorted(np.unique(np.quantile(old[m][old['part'] == 2], np.linspace(0, 1, q + 1)[1:-1])), d[m], side='right') for m in ('boosting|global', 'naive-bayes|global')]; return lev[0] * q + lev[1] + r * (1 - d['y'].astype(int))
    idx = {'regions': index(REGIONS), 'divisions': index(DIVISIONS), 'states': {int(s): i for i, s in enumerate(np.unique(new['state']))}}[name]; K = max(idx.values()) + 1; look = np.full(100, -1); look[list(idx)] = list(idx.values())
    def households(hh, z, full, st):
        keep = full <= c; u, first, i = np.unique(hh[keep], return_index=True, return_inverse=True); return sp.csr_matrix((np.ones(keep.sum()), (i, z[keep])), shape=(len(u), 2 * r)), full[keep][first], look[st[keep][first]], i, z[keep]
    n18 = np.bincount(hh18)[hh18]; X8, n8, g8, _, _ = households(hh18[scored], kind(old), n18[scored], old['state']); _, first = np.unique(hh18, return_index=True); a = n18[first] <= c; share = shares(n18[first][a], look[state18[first][a]], K, c)
    hh = H19.hh.to_numpy(); X, n, g, i, z = households(hh, kind(new), np.bincount(hh)[hh], new['state']); side = np.random.default_rng(seed + 100).permutation(len(n)) % 2; rows = [[np.flatnonzero((g == j) & (side == s)) for s in (0, 1)] for j in range(K)]; sizes = [tuple(len(v) for v in x) for x in rows]
    P = [(*predict(X8, n8, g8, share, K, U, margins(k, float(t))), margins(k, float(t))) for t in ts]; knobs, gates, level = make_plan(P, sizes, ts, delta, U); R = ceilings(X, n, rows, ts, knobs, gates, U, k); x = solve(R); assert x is not None, 'no certificate'
    bound = F(ceil((float(ts[0]) + x * float(ts[1] - ts[0]) + 2e-4) * 1000), 1000); x = (bound - ts[0]) / (ts[1] - ts[0]); cert = factor([[[up(v + 1e-9, 2**48) for v in y] for y in M] for M in R], x); assert cert, 'no exact certificate'
    print(f'{name}, households up to {c}, {mode} weights, seed {seed}: {K} groups of {min(map(sum, sizes))} to {max(map(sum, sizes))} households, {len(z)} of {len(hh)} adults; level planned from 2018 {level:.4f}; certified bound {float(bound)}; {time.time() - t0:.0f}s', flush=True)
    if seed == 0: write(f'results/household_{name}_{mode}', q, delta, U, ts, sizes, knobs, gates, x, (cert[0], cert[2]), patterns(z, i, n, side, g, K, c))
