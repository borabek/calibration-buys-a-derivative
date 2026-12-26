"""Prototype audit engine: certified global maximum of AUROC(B)-AUROC(A) over all blends.
Perfect calibration, prevalence 1/2. Gap(w) = 2(|a_w|^2-|b_w|^2). Branch on principal directions of A."""
import numpy as np, sys, time, heapq
from scipy.optimize import linprog
from common import *
def solve(a, b, eta, limit=50):
    K = len(a); c = a.mean(0); U, s, V = np.linalg.svd(a - c, full_matrices=False); d = max(1, int((s > 1e-6).sum())); tail = (s[d:] ** 2).sum(); V = V[:d]
    Z = (a - c) @ V.T                      # a_w = c + Z'w V, so |a_w|^2 = |c|^2 + 2<c,a_w-c> + |Z'w|^2
    lin = (c @ c) + 2 * (a - c) @ c; val = lambda w: 2 * (((w @ a) ** 2).sum() - ((w @ b) ** 2).sum())
    cuts = [2 * b @ b[i] - b[i] @ b[i] for i in range(K)] + [2 * b @ b.mean(0) - b.mean(0) @ b.mean(0)]
    best, wb = -9, None; nlp = 0; t0 = time.time()
    def improve(w):
        nonlocal best, wb
        for _ in range(60):                # convex-concave ascent by Frank-Wolfe with exact line search
            g = 2 * (a @ (w @ a) - b @ (w @ b)); i = g.argmax(); e = -w; e = e.copy(); e[i] += 1
            q = ((e @ a) ** 2).sum() - ((e @ b) ** 2).sum(); l = g @ e
            if l < 1e-12: break
            t = 1 if q >= 0 else min(1, -l / (2 * q)); w = w + t * e
        if val(w) > best: best, wb = val(w), w
    for i in range(K): improve(np.eye(K)[i])
    improve(np.full(K, 1 / K))
    def bound(lo, hi):
        nonlocal nlp
        lo, hi = lo - 1e-6, hi + 1e-6        # keeps solver tolerance from cutting off feasible blends
        obj = np.append(-(lin + Z @ (lo + hi)), 1.0); const = -(lo * hi).sum() + tail; last = 9
        for _ in range(40):
            C = np.array(cuts); A = np.vstack([np.hstack([C, -np.ones((len(C), 1))]), np.hstack([Z.T, np.zeros((d, 1))]), np.hstack([-Z.T, np.zeros((d, 1))])])
            r = linprog(obj, A, np.concatenate([np.zeros(len(C)), hi, -lo]), np.append(np.ones(K), 0)[None], [1], bounds=[(0, None)] * K + [(0, None)], method='highs'); nlp += 1
            if r.status == 2: return -9, None
            if r.status != 0: return 9, np.full(K, 1 / K)
            ub = 2 * (-r.fun + const); w = np.maximum(r.x[:K], 0); w /= w.sum(); bw = w @ b
            if ub <= best + eta or last - ub < eta / 20: break
            if bw @ bw - r.x[K] < eta / 40: break
            cuts.append(2 * b @ bw - bw @ bw); last = ub
        return ub, w
    lo, hi = Z.min(0), Z.max(0); ub, w = bound(lo, hi); improve(w); root = ub; H = [(-ub, 0, lo, hi, w)]; n = 0
    while H and -H[0][0] > best + eta and time.time() - t0 < limit:
        _, _, lo, hi, w = heapq.heappop(H); z = w @ Z; j = ((hi - z) * (z - lo)).argmax()
        m = z[j] if min(z[j] - lo[j], hi[j] - z[j]) > .15 * (hi[j] - lo[j]) else (lo[j] + hi[j]) / 2
        for side in (0, 1):
            l2, h2 = lo.copy(), hi.copy(); (h2 if side == 0 else l2)[j] = m; u, v = bound(l2, h2); n += 1
            if v is not None: improve(v)
            if u > best + eta: heapq.heappush(H, (-u, n, l2, h2, v))
    up = max(best + eta, -H[0][0]) if H else best + eta
    return dict(best=best, upper=up, nodes=n + 1, lps=nlp, sec=time.time() - t0, done=not H or -H[0][0] <= best + eta, support=int((wb > 1e-6).sum()), dim=d)
def law(rng, kind):
    """smooth: one logistic-normal; mixed: average of three; rough: a few random atoms"""
    if kind == 'mixed': return tilt(sum(random_law(rng, 60, False) for _ in range(3)) / 3 * .85 + .15 * random_law(rng, 60, True), np.linspace(0, 1, 61))
    return random_law(rng, 60, kind == 'rough')
def instance(rng, K, kind):
    """Every single group is an exact tie, so any win for B is hidden from one-group audits."""
    a = np.array([curve(law(rng, kind)) for _ in range(K)]); b = np.array([curve(law(rng, kind)) for _ in range(K)])
    na, nb = np.linalg.norm(a, axis=1), np.linalg.norm(b, axis=1); t = np.minimum(na, nb)
    return a * (t / na)[:, None], b * (t / nb)[:, None]      # shrinking = mixing with a perfect score, still calibrated
if __name__ == '__main__':
    mode, K, eta = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]); rng = np.random.default_rng(100 + K)
    if mode == 'verify':
        worst = 0; hid = 0
        for t in range(30):
            a, b = instance(rng, K, ('smooth', 'mixed', 'rough')[t % 3]); r = solve(a, b, eta, 4); f = face_maxima(2 * (a @ a.T - b @ b.T))
            assert r['best'] <= f[-1] + 1e-9 and f[-1] <= r['upper'] + 1e-8, (r, f); worst = max(worst, f[-1] - r['best']); hid += f[-1] > 1e-6
        print(f'verify K={K}: 30 tied instances, {hid} with a hidden win; engine brackets the truth every time; witness shortfall at most {worst:.1e}')
    else:
        for kind in sys.argv[4].split(','):
            R = [solve(*instance(rng, K, kind), eta, 5) for _ in range(5)]
            print(f'K={K:3d} eta={eta:g} {kind:6s} certified', sum(r['done'] for r in R), '/ 5  median sec %.2f' % np.median([r['sec'] for r in R]), 'nodes', [r['nodes'] for r in R], 'support', [r['support'] for r in R], 'gain %.1e..%.1e' % (min(r['best'] for r in R), max(r['best'] for r in R)), 'open %.1e' % max(r['upper'] - r['best'] for r in R))
