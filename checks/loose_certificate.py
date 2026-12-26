"""The certificates of study/loose_certificate.py on problems with a known answer.
1. The product inequality for samples in bunches, E prod phi(x_i) <= exp(sum_v M_v (phi_v^D - 1) / D), by listing all samples of small systematic designs with a start for every segment.
2. Random surveys from finite populations drawn systematically: every segment of D s households has its own random start among s and gives D households. The lists are the worst ones for
such a sample: the households at the places r, r + s, r + 2 s, ... of a segment are of one type, so a bunch says no more than one household. The plan comes from an earlier year.
The certified bound must lie above the true maximum over blends. For comparison the certificate that ignores the bunches is run on the same samples."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from itertools import product
from multiprocessing import Pool
import numpy as np
import robust_certificate as rc, design_certificate as dc, loose_certificate as lc
Q, R = rc.Q, rc.R; ENDS = {'auroc': (F(-1, 5), F(3, 5)), 'ap': (F(-1, 5), F(3, 5))}; dc.ENDS = lc.ENDS = ENDS
def inequality(rng):
    worst = 9.
    for _ in range(400):
        D, s, T = int(rng.integers(1, 5)), int(rng.integers(1, 5)), int(rng.integers(1, 4)); f = rng.choice([0., 1., 1.], (T, s, D)) + rng.exponential(rng.choice([.1, 1., 3.]), (T, s, D)); f = np.repeat(f[..., :1], D, -1) if rng.random() < .3 else f
        mean = np.mean([np.prod([f[t, r] for t, r in enumerate(x)]) for x in product(range(s), repeat=T)]); worst = min(worst, (f**D - 1).sum() / s / D - np.log(max(mean, 1e-300)))
    return worst
def gain(name, T): P, N = T[..., :R].reshape(T.shape[:-1] + (Q, Q)), T[..., R:].reshape(T.shape[:-1] + (Q, Q)); return rc.metric(name, P.sum(-2), N.sum(-2)) - rc.metric(name, P.sum(-1), N.sum(-1))
def problem(a, path=None):
    D, name, seed = a; rng = np.random.default_rng([22, seed]); K = int(rng.integers(2, 4)); J, tau = 40, 3000; use = rng.choice(Q, 3, replace=False); spots = np.array([x * Q + y + R * o for x in use for y in use for o in (0, 1)]); homes = []; like = rng.dirichlet(np.full(len(spots), 1.), 6)
    for _ in range(J): m = int(rng.integers(1, 4)); homes.append((spots[rng.choice(len(spots), m, p=like[rng.integers(6)])], rng.integers(150, 900, m)))
    size = np.array([w.sum() for _, w in homes]); true = np.zeros((J, 2 * R)); [np.add.at(true[j], z, w * min(tau, size[j]) // size[j]) for j, (z, w) in enumerate(homes)]; base = rng.dirichlet(np.ones(J)); count = np.array([len(z) for z, _ in homes]); plan = []
    for h in range(K): plan.append((int(rng.integers(3000, 9000)), int(rng.integers(2, 21)), .7 * base + .3 * rng.dirichlet(np.ones(J))))      # segments, interval, types
    def people(shift): return [rng.choice(J, (T, s), p=(1 - shift) * q + shift * rng.dirichlet(np.ones(J))) for T, s, q in plan]                 # the type at the places r, r + s, ... of each segment
    def draw(pop): return [np.repeat(x[np.arange(len(x)), rng.integers(x.shape[1], size=len(x))], D) for x in pop]
    before, now = people(.02), people(.02); nu = np.array([D / x.shape[1] * np.bincount(x.ravel(), minlength=J) @ true for x in now])
    def make(smp): i = np.concatenate(smp); m = count[i]; g = np.concatenate([np.full(len(x), h) for h, x in enumerate(smp)]); return rc.Sample(*rc.cut(np.repeat(np.arange(len(i)), m), np.concatenate([homes[j][0] for j in i]), np.concatenate([homes[j][1] for j in i]), tau), g, np.zeros(len(g), int), K, 7, tau, rc.edges_for(tau), F(0))
    W = np.vstack([np.eye(K), rng.dirichlet(np.ones(K), 3000)]); top = gain(name, W @ (nu / nu.sum(1, keepdims=True))).max(); old, new = draw(before), draw(now); res = []
    for B in (D, 1):
        try:
            p = lc.plan_all(make(old), name, F(0), F(1, 20), B); d = make(new); bound, x, cert = dc.certify(d, p); res.append(float(bound) - top)
            if path and B == D: dc.write_plan(path + '_plan.txt', d, p); dc.write_sample(path + '_sample.txt', d, p, x, cert); open(path + '_bunch.txt', 'w').write(f'{D} {lc.root(D)} 1/20\n')
        except (AssertionError, ValueError): res.append(None)
    return D, name, res[0], res[1]
if __name__ == '__main__':
    t0 = time.time(); w = inequality(np.random.default_rng(22)); print(f'product inequality on 400 small systematic designs: least slack in the exponent {w:.1e}', flush=True); assert w > -1e-9
    jobs = [(D, m, 100 * i + D) for i in range(10) for D in (3, 10) for m in ('auroc', 'ap')]
    with Pool(4) as pool: out = pool.map(problem, jobs, chunksize=1)
    for D in (3, 10):
        for m in ('auroc', 'ap'): x, y = [np.array([o[c] for o in out if o[0] == D and o[1] == m and o[c] is not None]) for c in (2, 3)]; print(f'bunches of {D}, {m}: {len(x)} of 10 with a certificate, below the truth {(x < 0).sum()}' + (f'; distance median {np.median(x):.3f}, least {x.min():.3f}' if len(x) else '') + f' | bunches ignored: {len(y)} certificates, below the truth {(y < 0).sum()}' + (f', least distance {y.min():.3f}' if len(y) else ''))
    x = [o[2] for o in out if o[2] is not None]; assert min(x) >= 0 and len(x) >= 20; print(f'{len(x)} certificates, all above the truth; {time.time() - t0:.0f}s')
