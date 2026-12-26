"""Constants when inner values overlap.
Part 1: smooth families whose inner values pass through the same places, some in opposite directions. The groups are the medians of the cells of a grid that is shifted at random in each of B blocks.
Predicted for the mean over the shifts: 12 k^2 |F_v - F_w|^2 -> I^3 with I = int (w^2 sum q_j^2 |x_j'|)^(1/3).
Part 2: gradient search for the largest 12 k^2 min_v |F_v - F_w|^2 over all laws on a grid of free cells, from random starts. The minimum over blends v of at most k groups is exact, over all faces. V_k is the value of the game in inner_values.py."""
import itertools, sys
from multiprocessing import Pool
import numpy as np
one = lambda t: np.ones_like(t)
FAM = {'equal masses, opposite directions, same range': (one, (lambda t: .5 * one(t),) * 2, (lambda t: .9 * t, lambda t: .95 - .9 * t ** 1.5), (lambda t: .9 * one(t), lambda t: 1.35 * t ** .5)),
       'masses 0.7 and 0.3, opposite directions': (lambda t: 1 + .5 * t, (lambda t: .7 * one(t), lambda t: .3 * one(t)), (lambda t: .1 + .5 * t + .4 * t ** 2, lambda t: 1 - t), (lambda t: .5 + .8 * t, one)),
       'three values, one of them in the other direction': (one, (lambda t: .4 * one(t), lambda t: .35 * one(t), lambda t: .25 * one(t)), (lambda t: t, lambda t: .2 + .7 * t ** 2, lambda t: 1 - t ** 1.3), (one, lambda t: 1.4 * t, lambda t: 1.3 * t ** .3)),
       'masses that change with the group': (one, (lambda t: .8 - .5 * t, lambda t: .2 + .5 * t), (lambda t: t, lambda t: 1 - .8 * t), (one, lambda t: .8 * one(t)))}
def smooth(f, k, B, R, seed, n=200000, m=100001):
    w, q, x, dx = f; rng = np.random.default_rng(seed); t = (np.arange(n) + .5) / n; W = w(t); W = W / W.mean(); H = sum(a(t) ** 2 * abs(d(t)) for a, d in zip(q, dx)); g = (W * W * H) ** (1 / 3); I = g.mean()
    Phi = np.r_[0, np.cumsum(g)] / g.sum(); T = np.arange(n + 1) / n; CW = np.r_[0, np.cumsum(W)] / n; s = np.linspace(0, 1, m); Fw = 0; out = []
    for a, X in zip(q, x): o = np.argsort(X(t)); Fw = Fw + np.interp(s, X(t)[o], np.cumsum((W * a(t))[o]) / n)
    for _ in range(R):
        cut = np.unique(np.r_[0, 1, np.arange(1, B) / B, *[c[(c > b / B) & (c < (b + 1) / B)] for b in range(B) for c in [(np.arange(k + 1) + rng.random()) / k]]]); mid = np.interp((cut[1:] + cut[:-1]) / 2, Phi, T); v = np.diff(np.interp(np.interp(cut, Phi, T), T, CW)); F = 0
        for a, X in zip(q, x): o = np.argsort(X(mid)); F = F + np.r_[0, np.cumsum((v * a(mid))[o])][np.searchsorted(X(mid)[o], s, side='right')]
        out.append(((F - Fw) ** 2).mean() * 12 * len(mid) ** 2)
    return np.mean(out), I ** 3, H.mean()
def soft(a): e = np.exp(a - a.max(-1, keepdims=True)); return e / e.sum(-1, keepdims=True)
def climb(z):
    k, N, S, B, steps, seed = z; rng = np.random.default_rng(seed); par = [rng.normal(size=(B, N, S + 1)) * 2, .3 * rng.normal(size=(B, N)), .3 * rng.normal(size=(B, S))]; mo = [np.zeros_like(p) for p in par]; ve = [np.zeros_like(p) for p in par]
    TT = [np.array(list(itertools.combinations(range(N), j))) for j in range(1, k + 1)]; V0 = [np.zeros((len(T), N)) for T in TT]; best = np.zeros(B)
    for it in range(1, steps + 1):
        P, w, l = soft(par[0]), soft(par[1]), soft(par[2]); F = P.cumsum(-1)[..., :-1]; Fw = (w[:, :, None] * F).sum(1); D = F - Fw[:, None]; G = np.einsum('bis,bjs,bs->bij', D, D, l); val, vs = [], []
        for T in TT:
            j = T.shape[1]; M = G[:, T[:, :, None], T[:, None, :]] + 1e-12 * np.eye(j); y = np.linalg.solve(M, np.ones(M.shape[:2] + (j, 1)))[..., 0]; c = y.sum(-1); ok = (y >= 0).all(-1) & (c > 0); c = np.where(ok, c, 1); val.append(np.where(ok, 1 / c, 9)); V = np.zeros((B, len(T), N)); np.put_along_axis(V, np.broadcast_to(T, (B,) + T.shape), y / c[..., None], 2); vs.append(V)
        val, V = np.concatenate(val, 1), np.concatenate(vs, 1); best = np.maximum(best, val.min(1)); tau = 3e-3 * 1e-3 ** (it / steps); p = soft(-val / tau); d = V - w[:, None]; r = np.einsum('bcg,bgs->bcs', d, F); pr = p[..., None] * r
        gF = 2 * np.einsum('bcs,bcg->bgs', pr, d) * l[:, None]; gw = -2 * np.einsum('bcs,bgs,bs->bg', pr, F, l); gl = (pr * r).sum(1); gP = np.concatenate([gF[..., ::-1].cumsum(-1)[..., ::-1], np.zeros((B, N, 1))], -1); lr = .05 * (1 - it / steps) + .002
        for i, (q, g) in enumerate(((P, gP), (w, gw), (l, gl))): g = q * (g - (q * g).sum(-1, keepdims=True)); mo[i] = .9 * mo[i] + .1 * g; ve[i] = .999 * ve[i] + .001 * g * g; par[i] += lr * mo[i] / (1 - .9 ** it) / (np.sqrt(ve[i] / (1 - .999 ** it)) + 1e-8)
    return 12 * k * k * best
if __name__ == '__main__':
    for name, f in FAM.items():
        r = [smooth(f, k, B, 12, 1) for k, B in ((40, 4), (160, 8), (640, 16), (2560, 32))]; print(f'{name}: 12 k^2 loss at k = 40, 160, 640, 2560: ' + ' '.join(f'{x[0]:.3f}' for x in r) + f'; predicted {r[0][1]:.3f}, at most {r[0][2]:.3f}', flush=True); assert abs(r[-1][0] / r[-1][1] - 1) < .06
    V = {2: 2.100, 3: 1.640, 4: 1.400}; C = [(2, 3, 8, 32), (2, 4, 10, 32), (2, 5, 12, 32), (2, 7, 16, 32), (3, 4, 10, 32), (3, 5, 12, 32), (3, 7, 16, 16), (4, 5, 12, 16), (4, 6, 14, 16), (4, 7, 16, 16)]; J = [(k, N, S, B, 900, s) for k, N, S, B in C for s in range(4)]
    with Pool(4) as pool: R = pool.map(climb, J, chunksize=1)
    for i, (k, N, S, B) in enumerate(C): q = np.concatenate(R[4 * i:4 * i + 4]); print(f'k={k}, {N} groups, {S} cells, {len(q)} random starts: largest 12 k^2 loss {q.max():.3f}, median {np.median(q):.3f}; V_k gives {V[k]:.3f}', flush=True); assert q.max() <= V[k] + 1e-3
