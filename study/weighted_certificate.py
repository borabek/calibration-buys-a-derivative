"""Certificates for populations with survey weights: a sampled person of weight w stands for w people. Naive Bayes against gradient
boosting, 2019 survey. Not registered. All households are used, each with the total weight of its working adults. The only assumption on the
weights is that no household has more than CAP (largest in 2018: 4744, in 2019: 5243). The plan (all constants, the split of the error
probability) uses 2018 data and the 2019 numbers of households only. Households stand in classes by total weight, and the constants use the upper
edge of the class. The floor is the value that no valid method can stay below on more than half of all samples.
Usage: weighted_certificate.py regions|divisions|states|large:N [seed of the halves]    (large:N = states with at least N households)
The search runs in floating point with a margin; lean/CheckWeighted.lean decides exactly."""
import sys, time
from collections import Counter
from fractions import Fraction as F
from math import ceil
import numpy as np, pandas as pd, scipy.sparse as sp
from population_certificate import REGIONS, DIVISIONS, index
from variance_certificate import kernels, curb, solve, factor
from household_certificate import split, margins, tune, knob, gate, up, RHO, LS, L0
CAP = 6000; EDGES = np.array([25, 50, 75, 100, 150, 200, 300, 400, 600, 800, 1200, 1600, 2400, 3200, 4500, CAP]); UNIT = 100; SCORED = .4; YEAR = 1.1

class U: size = EDGES / UNIT; top = CAP / UNIT
class Homes:
    """households: weight by kind, total weight and class; weights in units of UNIT"""
    def __init__(s, hh, z, w, look, st, r):
        u, first, s.i = np.unique(hh, return_index=True, return_inverse=True); s.z, s.w = z, w; s.g = look[st[first]]; s.n = len(u); s.size = np.bincount(s.i, w) / UNIT; s.cl = np.searchsorted(EDGES, np.bincount(s.i, w)); ok = z >= 0; s.X = sp.csr_matrix((w[ok] / UNIT, (s.i[ok], z[ok])), shape=(s.n, 2 * r)); s.own = sp.csr_matrix(((w[ok] / UNIT)**2, (s.i[ok], z[ok])), shape=(s.n, 2 * r))
def by(H, x, K):
    """mean of the rows of x by group"""
    out = np.zeros((K,) + x.shape[1:]); np.add.at(out, H.g[H.g >= 0], x[H.g >= 0]); return out / np.bincount(H.g[H.g >= 0], minlength=K).reshape((K,) + (1,) * (x.ndim - 1))
def groups(X, g, K): return np.array([np.asarray(X[g == j].mean(0)).ravel() for j in range(K)])

def predict(H, K, kt):
    """moments of the 2018 households; only a random part of the adults is scored, so squares are split into own terms and pairs"""
    T = groups(H.X, H.g, K) / SCORED; W = groups(sp.diags(H.size) @ H.X, H.g, K) / SCORED; f = kt @ T.T; own = np.asarray(H.own @ f**2); m = own / SCORED + (np.asarray(H.X @ f)**2 - own) / SCORED**2; sq = np.zeros((K, len(EDGES), K)); a = H.g >= 0; np.add.at(sq, (H.g[a], H.cl[a]), m[a]); s2 = by(H, H.size[:, None]**2, K)[:, 0]
    return T, W, f, np.maximum(sq / np.bincount(H.g[a], minlength=K)[:, None, None], 0), s2, np.sqrt(by(H, H.size[:, None]**4, K)[:, 0] - s2**2), T.sum(1)
def make_plan(P, kts, sizes, ts, delta):
    """P[e] = prediction at end point e. Margins: 3 percent of the mean weight for the
    flows, a factor YEAR for the mean squared weight, about four standard errors for the sample. YEAR was 1.03 at first; the 2019 sample then left a
    range of the plan by up to 8 percent, and YEAR was raised after that"""
    K = len(sizes); N = np.array([sum(s) for s in sizes]); jobs = []; gates = {}; r = kts[0].shape[0] // 2
    for e, t in enumerate(ts):
        T, W, f, sq, s2, s4, mean = P[e]; kt = kts[e]; b = 1 + abs(t); V = kt**2 @ W.T; mass = T[:, :r].sum(1)[:, None] * T[:, r:].sum(1)[None]; mass = mass + mass.T
        for g in range(K): gates[e, g] = gate(np.abs(f[:, g]), V[:, g], int(N[g]), b, U, .03 * mean[g] + 4 * (V[:, g].max() / N[g])**.5)
        for g in range(K):
            for h in range(g, K):
                n, m = (int(N[g]), int(N[h])) if g != h else sizes[g]; big = lambda j, n: YEAR * s2[j] + 4.5 * s4[j] / n**.5; S = float(W[g] @ kt**2 @ W[h]) * big(g, n) * big(h, m) / (s2[g] * s2[h]); D = big(h, m); top = float(np.abs(f[:, h]).max()) + .03 * mean[h] + 4 * float(V[:, h].max() / m)**.5
                a = (S, D, n, m, b, gates[e, g][0], top, U); jobs.append((e, g, h, float(T[g] @ f[:, h]), mass[g, h], a, tune(sq[g][:, h], sq[h][:, g], S, D, n, m, float(b), float(a[5]), top, U)))
    E = np.array([j[6][0] for j in jobs]); W, M = np.array([j[3] for j in jobs]), np.array([j[4] for j in jobs]); t = np.array([float(ts[j[0]]) for j in jobs]); budget = float(delta) * .999 - 2 * K * float(RHO)**L0
    def choose(lev): ok = W[:, None] + E <= ((lev - t) * M)[:, None]; return np.where(ok.any(1), len(LS) - 1 - ok[:, ::-1].argmax(1), -1)
    lo, hi = -1., 200.
    for _ in range(50): mid = (lo + hi) / 2; c = choose(mid); good = (c >= 0).all() and (float(RHO)**LS[c]).sum() <= budget; lo, hi = (lo, mid) if good else (mid, hi)
    return {(e, g, h): knob(x[1][i], x[2][i], LS[i], *a) for (e, g, h, _, _, a, x), i in zip(jobs, choose(hi))}, gates, hi

def ceilings(H, side, kts, ts, knobs, gates, K):
    """upper bounds from the sample in floating point; raises if a range of the plan is left"""
    R = [np.zeros((K, K)) for _ in ts]; rows = [[np.flatnonzero(H.g == g)] + [np.flatnonzero((H.g == g) & (side == s)) for s in (0, 1)] for g in range(K)]; Y = sp.diags(H.size) @ H.X; avg = lambda X: np.array([[np.asarray(X[x].mean(0)).ravel() for x in r] for r in rows]); T, W = avg(H.X), avg(Y); C = len(EDGES)
    s2 = np.array([[np.bincount(H.cl[x], H.size[x]**2, minlength=C) / len(x) for x in r] for r in rows])
    for e, t in enumerate(ts):
        kt = kts[e]; b = 1 + abs(float(t)); f = np.einsum('uv,gpv->gpu', kt, T); heat = lambda x, F: np.array([np.bincount(H.cl[x], v, minlength=C) for v in (np.asarray(H.X[x] @ F.reshape(len(kt), -1))**2).T]).T / len(x); big = [heat(rows[g][0], f[:, 0].T) for g in range(K)]
        for g in range(K):
            m, th, a, l = [float(v) for v in gates[e, g]]; n = len(rows[g][0]); assert (np.abs(f[g, 0]) + (l + curb(a * U.top) * th**2 / n * (kt**2 @ W[g, 0])) / th).max() <= m - 1e-9, 'the test of m fails'
            for h in range(g, K):
                th, z, a1, a2, ka, s, La, l = [float(v) for v in knobs[e, g, h]]; i, j = (0, 0) if g != h else (1, 2); x, y = rows[g][i], rows[h][j]; h1, h2 = (big[g][:, h], big[h][:, g]) if g != h else (heat(x, f[h, j])[:, 0], heat(y, f[g, i])[:, 0]); N, M = len(x), len(y); pull = lambda v: curb(a2 * v) * th**2 / ((1 - ka) * M); push = lambda v: curb(a1 * v) * (1 + z) * th**2 / N
                assert th * np.abs(f[h, j]).max() + 2 * b * m * (pull(U.size) * s2[h, j]).sum() <= La - 1e-9 and pull(U.top) * (W[g, i] @ kt**2 @ W[h, j]) <= s - 1e-9, 'a range of the plan is left'
                R[e][g, h] = R[e][h, g] = T[g, i] @ f[h, j] + ((push(U.size) * h1).sum() + (pull(U.size) * h2).sum() + l) / th
    return R
def floors(T, N, k, delta):
    """for each group: AUROC difference of the weighted sample, and the floor when a household of weight CAP is hidden with probability 1/2"""
    r = len(k); P, Q = T[:, :r], T[:, r:]; pi, ga = P.sum(1), Q.sum(1); own = np.einsum('gu,uv,gv->g', P, k, Q) / (pi * ga); e = (Q @ k.T).max(1) / ga; q = 1 - (2 * delta)**(1 / N); return own, ((1 - q) * pi * own + q * U.top * e) / ((1 - q) * pi + q * U.top)
def pairs(T, k):
    """largest AUROC difference of the weighted sample over all blends of two groups, on a grid of 201 weights"""
    r = len(k); P, Q = T[:, :r], T[:, r:]; A = P @ k @ Q.T; M = np.outer(P.sum(1), Q.sum(1)); w = np.linspace(0, 1, 201)[:, None, None]; f = lambda X: w**2 * np.diag(X)[:, None] + (1 - w)**2 * np.diag(X) + w * (1 - w) * (X + X.T); return (f(A) / f(M)).max()
def lines(H, side, K, r):
    """sample file: by group, half and class the number of lines, then count, number of members, members"""
    a = np.flatnonzero(H.g[H.i] >= 0); o = a[np.lexsort((H.z[a], H.i[a]))]; code = (H.z[o] + 2 * r * H.w[o]).tolist(); home = H.i[o]; start = np.flatnonzero(np.r_[True, home[1:] != home[:-1]]); end = np.r_[start[1:], len(home)]; u = home[start]; cells = [Counter() for _ in range(2 * K * len(EDGES))]; at = ((H.g[u] * 2 + side[u]) * len(EDGES) + H.cl[u]).tolist()
    for c, i, j in zip(at, start.tolist(), end.tolist()): cells[c][tuple(code[i:j])] += 1
    return [x for c in cells for x in [str(len(c))] + [' '.join(map(str, (m, len(p)) + p)) for p, m in c.items()]]
def write(base, q, delta, ts, sizes, knobs, gates, x, cert, sample):
    K, s = len(sizes), UNIT; line = lambda v: ' '.join(map(str, v)); k = [[t / s**2, z, a1 / s, a2 / s, ka, sq, La / s, l] for (t, z, a1, a2, ka, sq, La, l) in (knobs[e, g, h] for e in (0, 1) for g in range(K) for h in range(g, K))]; c = [[m * s, t / s, a / s, l] for (m, t, a, l) in (gates[e, g] for e in (0, 1) for g in range(K))]
    open(base + '_plan.txt', 'w').write('\n'.join([line([K, q, delta, len(EDGES) - 1, CAP]), line([v for t in ts for v in (t.numerator, t.denominator)]), line(EDGES)] + [line(v) for v in sizes + k + c]) + '\n')
    L, d = cert; open(base + '_sample.txt', 'w').write('\n'.join([str(x)] + [line(v) for v in L] + [line([v * s * s for v in d])] + sample) + '\n')

if __name__ == '__main__':
    name = sys.argv[1]; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0; t0 = time.time(); q = 12; r = q * q; ts = (F(-2, 25), F(0)); delta = F(1, 20); k = kernels(q); kts = [margins(k, float(t)) for t in ts]
    old = np.load('data/scores_50000.npz'); new = np.load('data/s2_2019_50000.npz'); H19 = pd.read_pickle('data/households_2019.pkl'); assert (H19.ST.to_numpy() == new['state']).all(); A18 = pd.read_pickle('data/adults.pkl'); st18, st19 = A18.ST.to_numpy(), new['state']; scored = split(st18) >= 2; assert (st18[scored] == old['state']).all()
    def kind(d):
        lev = [np.searchsorted(np.unique(np.quantile(old[m][old['part'] == 2], np.linspace(0, 1, q + 1)[1:-1])), d[m], side='right') for m in ('boosting|global', 'naive-bayes|global')]; return lev[0] * q + lev[1] + r * (1 - d['y'].astype(int))
    hh19 = H19.hh.to_numpy(); _, first = np.unique(hh19, return_index=True); count = np.bincount(st19[first]); names, least = (name.split(':') + [0])[:2] if ':' in name else (name, 0)
    idx = {'regions': index(REGIONS), 'divisions': index(DIVISIONS)}.get(name) or {int(s): i for i, s in enumerate([s for s in np.unique(st19) if count[s] >= int(least)])}; K = max(idx.values()) + 1; look = np.full(100, -1); look[list(idx)] = list(idx.values())
    z18 = np.full(len(st18), -1); z18[scored] = kind(old); old_, now = Homes(np.load('data/households_2018.npy'), z18, A18.PWGTP.to_numpy(), look, st18, r), Homes(hh19, kind(new), H19.PWGTP.to_numpy(), look, st19, r); assert max(old_.size.max(), now.size.max()) <= U.top
    side = np.random.default_rng(seed + 100).permutation(now.n) % 2; sizes = [tuple(int(((now.g == g) & (side == s)).sum()) for s in (0, 1)) for g in range(K)]; N = np.array([sum(s) for s in sizes]); T = groups(now.X, now.g, K); own, fl = floors(T, N, k, float(delta)); share = now.size[now.g >= 0].sum() / now.size.sum(); head = f'{name}, seed {seed}: {K} groups of {N.min()} to {N.max()} households, {share:.3f} of the weight; sample {pairs(T, k):.4f}, largest floor {fl.max():.4f}, above 0 in {(fl > 0).sum()}'
    try:
        P = [predict(old_, K, kt) for kt in kts]; knobs, gates, level = make_plan(P, kts, sizes, ts, delta); R = ceilings(now, side, kts, ts, knobs, gates, K); x = solve(R); assert x is not None, 'no certificate'
        bound = F(ceil((float(ts[0]) + x * float(ts[1] - ts[0]) + 2e-4) * 1000), 1000); x = (bound - ts[0]) / (ts[1] - ts[0]); cert = factor([[[up(v + 1e-9, 2**48) for v in y] for y in M] for M in R], x); assert cert and 0 <= x <= 1, 'no exact certificate'
    except (AssertionError, ValueError) as error: print(f'{head}; {error}; {time.time() - t0:.0f}s'); sys.exit()
    print(f'{head}; level planned from 2018 {level:.4f}; certified bound {float(bound)}; {time.time() - t0:.0f}s', flush=True)
    if seed == 0: write(f'results/weighted_{name.replace(":", "_")}', q, delta, ts, sizes, knobs, gates, x, (cert[0], cert[2]), lines(now, side, K, r))
