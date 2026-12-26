"""The certificates of study/robust_certificate.py on problems with a known answer.
1. The whole-number tables: on random populations the form of the average-precision table must lie above total * positives * (difference - t), and
the AUROC table must give positives * negatives * (difference - t).
2. Random surveys: every group consists of cells with their own laws and weights, members of a household depend on each other. Four kinds:
plain; weights that are off by up to one fiftieth, in the direction that favours the first score on this very sample; the most misleading of ten samples (its law is at
most ten times the law of independent draws); a heavy household, far above the cut, that a sample contains about once. The certified bound must lie above the true maximum over blends."""
import sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np
import robust_certificate as rc
Q, R = rc.Q, rc.R; rc.ENDS = {'auroc': (F(-1, 5), F(3, 5)), 'ap': (F(-1, 5), F(3, 5))}
def gain(name, T): P, N = T[..., :R].reshape(T.shape[:-1] + (Q, Q)), T[..., R:].reshape(T.shape[:-1] + (Q, Q)); return rc.metric(name, P.sum(-2), N.sum(-2)) - rc.metric(name, P.sum(-1), N.sum(-1))
def tables(rng):
    worst, tight, exact = 9., 0., 0.
    for rep in range(12):
        T = rng.dirichlet(np.full(2 * R, .1), 200) * rng.uniform(1, 1e6, (200, 1)); n = Q - int(rng.integers(3)); lev = np.r_[np.arange(R), np.arange(R)]; T[:, lev // Q >= n] = 0; T[:, lev % Q >= n] = 0; vals = [rc.values(np.arange(Q), n)] * 2; pos = np.r_[np.ones(R), np.zeros(R)]; sl = []; t = F(int(rng.integers(-20, 60)), 100); e = T.sum(1); f = [np.stack([(T * (vals[s][lev // Q if s == 0 else lev % Q] <= i)).sum(1) / e for i in range(Q)], 1) for s in (0, 1)]; use = rng.random(200) < .5
        lo = [np.floor(x[use].min(0) * 10000) for x in f]; keep = use & (e > 0)
        if min(x.min() for x in lo) <= 0: lo = [np.maximum(x, 1) for x in lo]; keep = use & np.all([(f[s] >= lo[s] / 10000).all(1) for s in (0, 1)], 0)
        for s in (0, 1): sl.append([(F(int(rng.integers(0, 1001)), 1000), F(int(rng.integers(0, 1001)), 1000), F(int(rng.integers(30, 3000)), 1000), F(int(lo[s][i]), 10000)) for i in range(Q)])
        M = rc.ap_tables(sl, vals, [t])[0] / rc.DEN['ap']; T = T[keep]; e = T.sum(1); p = T @ pos; form = np.einsum('gu,uv,gv->g', T, M, T) / (e * p); worst = min(worst, (form - (gain('ap', T) - float(t))).min()); t2 = F(int(rng.integers(-10, 30)), 50); M = rc.auroc_tables([t2])[0] / rc.DEN['auroc']; tight = max(tight, np.abs(np.einsum('gu,uv,gv->g', T, M, T) / (p * (e - p)) - (gain('auroc', T) - float(t2))).max())
        # with the references of one population the two sides agree for it, up to the rounding of the references and of the table
        x = T[0]; own = []
        for s in (0, 1): v = vals[s][lev // Q if s == 0 else lev % Q]; P, U, N = [np.array([x[c].sum() for c in cs]) for cs in ([(v == i) & (pos > 0) for i in range(Q)], [(v <= i) & (pos > 0) for i in range(Q)], [v <= i for i in range(Q)])]; own.append([(F(round(U[i] / N[i] * 10**6), 10**6), F(round(P[i] / N[i] * 10**6), 10**6), F(1), F(int(np.floor(N[i] / x.sum() * 10000)), 10000)) for i in range(Q)])
        if all(y[3] > 0 for o in own for y in o): M = rc.ap_tables(own, vals, [t])[0] / rc.DEN['ap']; exact = max(exact, abs(x @ M @ x / (e[0] * p[0]) - (gain('ap', x[None])[0] - float(t))))
    return worst, tight, exact
def problem(a):
    kind, name, seed = a; rng = np.random.default_rng([20, seed]); K = int(rng.integers(2, 5)); J, cells = 50, 4; tau = 3000; use = rng.choice(Q, 4 if name == 'auroc' else 3, replace=False); spots = np.array([x * Q + y + R * o for x in use for y in use for o in (0, 1)]); homes = []; like = rng.dirichlet(np.full(len(spots), .3 if name == 'auroc' else 1.), 6)
    for _ in range(J): m = int(rng.integers(1, 4)); homes.append((spots[rng.choice(len(spots), m, p=like[rng.integers(6)])], rng.integers(150, 900, m)))
    if kind == 3: homes.append((np.array([spots[rng.integers(len(spots))]]), np.array([50 * tau])))
    J = len(homes); size = np.array([w.sum() for _, w in homes]); true = np.zeros((J, 2 * R)); [np.add.at(true[j], z, w * min(tau, size[j]) // size[j]) for j, (z, w) in enumerate(homes)]
    base = rng.dirichlet(np.ones(50)); law, nu, cell, g, n = [], np.zeros((K, 2 * R)), [], [], []
    for h in range(K):
        for c in range(cells):
            q = .6 * base + .4 * rng.dirichlet(np.ones(50)); m = int(np.exp(rng.uniform(np.log(4000 if name == 'auroc' else 12000), np.log(25000 if name == 'auroc' else 75000))))
            if kind == 3: q = np.r_[q * (1 - 1 / m), 1 / m]
            law.append(q); n.append(m); nu[h] += int(np.rint(m * .4)) * (q @ true); cell.append(np.full(m, len(law))); g.append(np.full(m, h))
    cell, g = np.concatenate(cell), np.concatenate(g); part = rc.parts(cell, 7)
    def draw():
        i = np.concatenate([rng.choice(J, m, p=q) for m, q in zip(n, law)]); m = np.array([len(z) for z, _ in homes])[i]; return np.repeat(np.arange(len(i)), m), np.concatenate([homes[j][0] for j in i]), np.concatenate([homes[j][1] for j in i])
    rho, logC = F(int(kind == 1), 50), int(kind == 2); S = [draw() for _ in range(10 if kind == 2 else 1)]
    def sums(s): X, size = rc.cut(*s, tau); return np.array([np.asarray(X[(g == h) & (part > 0)].sum(0)).ravel() for h in range(K)])
    W = np.vstack([np.eye(K), rng.dirichlet(np.ones(K), 4000), rng.dirichlet(np.full(K, .3), 4000)]); top = lambda T: gain(name, W @ (T / T.sum(1, keepdims=True))).max(); s = min(S, key=lambda s: top(sums(s))) if kind == 2 else S[0]
    if kind == 1:                                                  # raise the weight of the kinds that favour the first score, lower the others; the sample decides which
        T = sums(s).sum(0); e = np.array([gain(name, (T + np.eye(2 * R)[z] * T.sum() * 1e-4)[None])[0] for z in range(2 * R)]) - gain(name, T[None])[0]; w = np.rint(s[2] / (1 + .0165 * np.sign(e[s[1]]))).astype(int); assert (50 * np.abs(w - s[2]) <= w).all(); s = (s[0], s[1], w)
    X, size = rc.cut(*s, tau); d = rc.Sample(X, size, g, cell, K, 7, tau, rc.edges_for(tau), rho); assert (d.part == part).all()
    try: p = rc.plan_all(d, name, rho, F(1, 20) / 10**logC); bound = float(rc.certify(d, p)[0])
    except (AssertionError, ValueError): return kind, name, None
    return kind, name, bound - top(nu)
if __name__ == '__main__':
    t0 = time.time(); w, t, x = tables(np.random.default_rng(20)); print(f'tables: least excess of the average-precision form {w:.1e}, at its own reference point it is off by at most {x:.1e}; largest error of the AUROC form {t:.1e}', flush=True); assert w > -1e-9 and t < 1e-9 and x < 1e-3; names = ['plain', 'weights off by 1/50, chosen after the sample', 'most misleading of ten samples', 'rare heavy household']; jobs = [(k, m, 100 * i + k) for i in range(8) for k in range(4) for m in ('auroc', 'ap')]
    with Pool(4) as pool: out = pool.map(problem, jobs, chunksize=1)
    for k in range(4):
        for m in ('auroc', 'ap'): x = np.array([o[2] for o in out if o[0] == k and o[1] == m and o[2] is not None]); print(f'{names[k]}, {m}: {len(x)} of 8 with a certificate, below the truth {(x < 0).sum()}' + (f'; distance median {np.median(x):.3f}, least {x.min():.3f}' if len(x) else ''))
    x = [o[2] for o in out if o[2] is not None]; assert min(x) >= 0 and len(x) >= 40; print(f'{len(x)} certificates, all above the truth; {time.time() - t0:.0f}s')
