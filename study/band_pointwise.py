"""A narrower confidence bound for the largest AUROC difference over ALL blends.

Let w* be a blend where the true difference Delta is largest. It is unknown but it does not depend on the sample. So
    P( Delta(w*) <= D(w*) + z s(w*) ) -> 1 - alpha   and therefore   max Delta <= sup_w [ D(w) + z s(w) ]
with probability at least 1 - alpha in the limit, with the ONE-blend critical value z = 1.645. No correction for the number
of blends or groups is needed. (The intersection-union principle; compare intersection bounds in econometrics.)
s(w) is the standard error from the influence function of the AUROC of a blend.

`coverage`: test on simulated groups.   no argument: the states, 2018 confirmation part."""
import json, sys, time
from multiprocessing import Pool
import numpy as np
Z = 1.6448536269514722

class Problem:
    """cells: groups x cells counts; idx = (level of A, level of B, outcome) of every cell"""
    def __init__(self, cells, idx):
        self.n = cells.sum(1); self.s = cells / self.n[:, None]; self.a, self.b, self.y = idx; self.K = len(cells); self.L = [self.a.max() + 1, self.b.max() + 1]
        self.T = [(np.stack([np.bincount(l, r * self.y, L) for r in self.s]), np.stack([np.bincount(l, r * (1 - self.y), L) for r in self.s])) for l, L in zip((self.a, self.b), self.L)]
    def stats(self, W, block=512):
        """difference and standard error for every row of W"""
        W = np.atleast_2d(W); D = np.empty(len(W)); S = np.empty(len(W)); pos = self.y == 1
        for i in range(0, len(W), block):
            w = W[i:i + block]; num = 0; H = 0
            for sg, l, (Tp, Tq) in zip((-1, 1), (self.a, self.b), self.T):
                p, q = w @ Tp, w @ Tq; below = np.cumsum(q, 1) - q / 2; above = p.sum(1, keepdims=True) - np.cumsum(p, 1) + p / 2
                num = num + sg * (p * below).sum(1); H = H + sg * np.where(pos, below[:, l], above[:, l])
            P, Q = p.sum(1), q.sum(1); d = num / (P * Q); H = (H - d[:, None] * np.where(pos, Q[:, None], P[:, None])) / (P * Q)[:, None]
            v = (H * H) @ self.s.T - (H @ self.s.T)**2; D[i:i + block] = d; S[i:i + block] = np.sqrt((w * w * np.maximum(v, 0) / self.n).sum(1))
        return D, S
    def bound(self, z=Z, rng=None, grid=19):
        """sup over blends of D + z s: all singles, all pairs on a grid, then local improvement from the best ones with any groups"""
        K = self.K; rng = rng or np.random.default_rng(0); i, j = np.triu_indices(K, 1); g = np.linspace(0, 1, grid + 2)[1:-1]; W = np.zeros((len(i) * grid, K)); r = np.arange(len(W))
        W[r, np.repeat(i, grid)] = np.tile(g, len(i)); W[r, np.repeat(j, grid)] = 1 - np.tile(g, len(i)); W = np.vstack([np.eye(K), np.full(K, 1 / K), rng.dirichlet(np.full(K, .1), 300), W])
        D, S = self.stats(W); f = D + z * S; top = D.max(); keep = W[np.argsort(-f)[:12]].copy(); val = np.sort(f)[::-1][:12].copy(); step = .1
        for _ in range(14):                                       # move weight `step` from the blend towards every single group, both signs
            C = np.concatenate([(1 - step) * keep[:, None] + step * np.eye(K)[None], np.maximum(keep[:, None] - step * np.eye(K)[None], 0) + 1e-15], 1); C /= C.sum(2, keepdims=True)
            D, S = self.stats(C.reshape(-1, K)); F = (D + z * S).reshape(len(keep), -1); m = F.argmax(1); b = F.max(1); up = b > val + 1e-9; keep[up] = C[np.flatnonzero(up), m[up]]; val[up] = b[up]; top = max(top, D.max())
            if not up.any(): step /= 2
        return top, val.max(), keep[val.argmax()]

def truth(T, idx):
    p = Problem(T, idx); return p.bound(z=0)[1]
def simulate(job):
    n0, rep, design = job; rng = np.random.default_rng([n0, rep, design]); K = 8; L = 12; r0 = np.random.default_rng(100 + design); idx = [v.ravel() for v in np.meshgrid(np.arange(L), np.arange(L), [0, 1], indexing='ij')]; A, B, Y = idx; x = np.linspace(-2.2, 2.2, L); T = []
    for g in range(K):
        if design < 4: sa, sb, pr, ea, eb = r0.normal(0, .7), r0.normal(0, .7), r0.uniform(.15, .5), .8, .8             # shifted scores: a sharp best pair
        elif design == 4: sa, sb, pr, ea, eb = 0, 0, .3, .8, .8                                                     # every blend ties at zero
        else: sa, sb, pr, ea, eb = 0, 0, r0.uniform(.15, .5), .8, (1.0 if g == 0 else .5)                                # one best group
        c = np.exp(-.5 * (x[A] - ea * (Y - .5) - sa)**2 - .5 * (x[B] - eb * (Y - .5) - sb)**2); c = np.where(Y == 1, pr * c / c[Y == 1].sum(), (1 - pr) * c / c[Y == 0].sum()); T.append(c)
    T = np.array(T); C = np.stack([rng.multinomial(n0, t) for t in T]); top, up, _ = Problem(C.astype(float), idx).bound(rng=rng); return n0, design, top, up, truth(T, idx)

def states(job):
    a, b, v = job; d = np.load('data/scores_50000.npz'); k = d['part'] == 3; y = d['y'][k].astype(int); g = np.unique(d['state'][k], return_inverse=True)[1]; K = g.max() + 1
    lev = lambda s: np.searchsorted(np.unique(np.quantile(s, np.linspace(0, 1, 61)[1:-1])), s, side='right'); code, inv = np.unique(np.stack([lev(d[f'{a}|{v}'][k]), lev(d[f'{b}|{v}'][k]), y]), axis=1, return_inverse=True)
    C = np.zeros((K, code.shape[1])); np.add.at(C, (g, inv.ravel()), 1); top, up, w = Problem(C, code).bound(); return a, b, top, up, w.tolist()

if __name__ == '__main__':
    t = time.time()
    with Pool(5) as pool:
        if sys.argv[1:] == ['coverage']:
            R = np.array(pool.map(simulate, [(n, r, q) for n in (100, 400, 1600) for q in range(6) for r in range(400)], chunksize=20))
            for n in (100, 400, 1600):
                for q in range(6):
                    s = R[(R[:, 0] == n) & (R[:, 1] == q)]; print(f'n={n:4d} design {q}: true max {s[0, 4]:+.4f}, mean estimate {s[:, 2].mean():+.4f}, mean width above it {(s[:, 3] - s[:, 2]).mean():.4f}, mean excess over the truth {(s[:, 3] - s[:, 4]).mean():.4f}, coverage {(s[:, 3] >= s[:, 4] - 1e-6).mean():.3f}')
        else:
            from run_audit import NAMES
            old = {(r['A'], r['B']): r for r in json.load(open('results/states_band.json'))}; R = pool.map(states, [(a, b, 'global') for a in NAMES for b in NAMES if a != b], chunksize=2)
            wn = np.array([r[3] - r[2] for r in R]); wo = np.array([old[r[0], r[1]]['width'] for r in R])
            print(f'{len(R)} ordered pairs: B behind on every blend in the sample {sum(r[2] <= 0 for r in R)}, with 95% confidence {sum(r[3] <= 0 for r in R)} (all-blend band: {sum(o["best"] + o["width"] <= 0 for o in old.values())})')
            print(f'width: median {np.median(wn):.4f}, was {np.median(wo):.4f}; median ratio {np.median(wn / wo):.2f}, from {(wn / wo).min():.2f} to {(wn / wo).max():.2f}'); json.dump([dict(A=r[0], B=r[1], best=r[2], upper=r[3], w=r[4]) for r in R], open('results/states_band_pointwise.json', 'w'), indent=1)
            for r in R:
                if r[2] <= 0 < r[3]: print('  still open:', r[0], 'over', r[1], f'{r[2]:+.4f}, bound {r[3]:+.4f}')
    print(f'{time.time() - t:.0f}s')
