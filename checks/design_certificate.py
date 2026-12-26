"""The certificates of study/design_certificate.py on problems with a known answer.
1. The product inequality behind the theorem, E prod phi(x_i) <= exp(sum_v M_v (phi_v - 1)), by listing all samples of small lists: samples without replacement and
samples from two strata with different rates. For systematic sampling with one random start it can fail; the check shows a case.
2. Random surveys from finite populations: every group is a list of households in strata that the program does not know, with rates between 5 and 60 percent; the sample is
drawn without replacement; the plan comes from an earlier year with a population that has changed. Four kinds: plain; weights that are off by up to one fiftieth, in the direction that
favours the first score on this very sample; the most misleading of ten samples (its law is at most ten times the law of the design); every stratum sorted by type and
sampled at the rate of 60 percent. The certified bound must lie above the true maximum over blends."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from itertools import combinations, product
from multiprocessing import Pool
import numpy as np
import robust_certificate as rc, design_certificate as dc
Q, R = rc.Q, rc.R; dc.ENDS = {'auroc': (F(-1, 5), F(3, 5)), 'ap': (F(-1, 5), F(3, 5))}
def inequality(rng):
    worst = 9.
    for _ in range(300):
        parts, logs = [], 0.
        for _ in range(int(rng.integers(1, 3))):
            N = int(rng.integers(2, 9)); n = int(rng.integers(1, N + 1)); f = rng.choice([0., 1., 1.]) + rng.exponential(rng.choice([.1, 1., 5.]), N); parts.append(np.mean([np.prod(f[list(c)]) for c in combinations(range(N), n)])); logs += n / N * (f - 1).sum()
        worst = min(worst, logs - np.log(max(np.prod(parts), 1e-300)))
    f = np.array([2., .1] * 4); step = 2; systematic = np.mean([np.prod(f[s::step]) for s in range(step)]); return worst, systematic, np.exp(len(f) / step / len(f) * (f - 1).sum())
def gain(name, T): P, N = T[..., :R].reshape(T.shape[:-1] + (Q, Q)), T[..., R:].reshape(T.shape[:-1] + (Q, Q)); return rc.metric(name, P.sum(-2), N.sum(-2)) - rc.metric(name, P.sum(-1), N.sum(-1))
def problem(a, path=None):
    kind, name, seed = a; rng = np.random.default_rng([21, seed]); K = int(rng.integers(2, 5)); J, strata, tau = 50, 4, 3000; use = rng.choice(Q, 4 if name == 'auroc' else 3, replace=False); spots = np.array([x * Q + y + R * o for x in use for y in use for o in (0, 1)]); homes = []; like = rng.dirichlet(np.full(len(spots), .3 if name == 'auroc' else 1.), 6)
    for _ in range(J): m = int(rng.integers(1, 4)); homes.append((spots[rng.choice(len(spots), m, p=like[rng.integers(6)])], rng.integers(150, 900, m)))
    size = np.array([w.sum() for _, w in homes]); true = np.zeros((J, 2 * R)); [np.add.at(true[j], z, w * min(tau, size[j]) // size[j]) for j, (z, w) in enumerate(homes)]; base = rng.dirichlet(np.ones(J)); plan = []
    for h in range(K):
        for _ in range(strata): n = int(np.exp(rng.uniform(np.log(3000 if name == 'auroc' else 10000), np.log(20000 if name == 'auroc' else 60000)))); rate = .6 if kind == 3 else rng.uniform(.05, .6); plan.append((h, n, int(n / rate), .6 * base + .4 * rng.dirichlet(np.ones(J))))
    def people(shift): return [(h, n, np.sort(rng.choice(J, N, p=(1 - shift) * q + shift * rng.dirichlet(np.ones(J))))) for h, n, N, q in plan]
    count = np.array([len(z) for z, _ in homes])
    def draw(pop):
        i = np.concatenate([rng.choice(x, n, replace=False) for _, n, x in pop]); m = count[i]; return np.repeat(np.arange(len(i)), m), np.concatenate([homes[j][0] for j in i]), np.concatenate([homes[j][1] for j in i])
    g = np.concatenate([np.full(n, h) for h, n, _, _ in plan]); rho, logC = F(int(kind == 1), 50), int(kind == 2); before, now = people(.02), people(.02); nu = np.zeros((K, 2 * R))
    for h, n, x in now: nu[h] += n / len(x) * np.bincount(x, minlength=J) @ true
    S = [draw(now) for _ in range(10 if kind == 2 else 1)]
    def sums(s): X, _ = rc.cut(*s, tau); return np.array([np.asarray(X[g == h].sum(0)).ravel() for h in range(K)])
    W = np.vstack([np.eye(K), rng.dirichlet(np.ones(K), 4000), rng.dirichlet(np.full(K, .3), 4000)]); top = lambda T: gain(name, W @ (T / T.sum(1, keepdims=True))).max(); s = min(S, key=lambda s: top(sums(s))) if kind == 2 else S[0]
    if kind == 1:                                                  # raise the weight of the kinds that favour the first score, lower the others; the sample decides which
        T = sums(s).sum(0); e = np.array([gain(name, (T + np.eye(2 * R)[z] * T.sum() * 1e-4)[None])[0] for z in range(2 * R)]) - gain(name, T[None])[0]; w = np.rint(s[2] / (1 + .0165 * np.sign(e[s[1]]))).astype(int); assert (50 * np.abs(w - s[2]) <= w).all(); s = (s[0], s[1], w)
    make = lambda s: rc.Sample(*rc.cut(*s, tau), g, np.zeros(len(g), int), K, 7, tau, rc.edges_for(tau), rho)
    try:
        p = dc.plan_all(make(draw(before)), name, rho, F(1, 20) / 10**logC); d = make(s); bound, x, cert = dc.certify(d, p)
        if path: dc.write_plan(path + '_plan.txt', d, p); dc.write_sample(path + '_sample.txt', d, p, x, cert)
    except (AssertionError, ValueError): return kind, name, None
    return kind, name, float(bound) - top(nu)
if __name__ == '__main__':
    t0 = time.time(); w, s, b = inequality(np.random.default_rng(21)); print(f'product inequality on 300 small designs: least slack in the exponent {w:.1e}; systematic sampling with one start: {s:.3f} against the bound {b:.3f}', flush=True); assert w > -1e-9 and s > b
    names = ['plain', 'weights off by 1/50, chosen after the sample', 'most misleading of ten samples', 'rate of 60 percent in every stratum']; jobs = [(k, m, 100 * i + k) for i in range(8) for k in range(4) for m in ('auroc', 'ap')]
    with Pool(4) as pool: out = pool.map(problem, jobs, chunksize=1)
    for k in range(4):
        for m in ('auroc', 'ap'): x = np.array([o[2] for o in out if o[0] == k and o[1] == m and o[2] is not None]); print(f'{names[k]}, {m}: {len(x)} of 8 with a certificate, below the truth {(x < 0).sum()}' + (f'; distance median {np.median(x):.3f}, least {x.min():.3f}' if len(x) else ''))
    x = [o[2] for o in out if o[2] is not None]; assert min(x) >= 0 and len(x) >= 40; print(f'{len(x)} certificates, all above the truth; {time.time() - t0:.0f}s')
