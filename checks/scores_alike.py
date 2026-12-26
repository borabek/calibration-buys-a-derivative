"""The random model when the two scores vary alike: a_g and b_g have correlation c in every direction, variances r/m and 1/m.
Claim: with l+ > 0 > l- the eigenvalues of the 2x2 covariance times diag(1, -1), the win of every blend is l+ |x_v|^2 - |l-| |y_v|^2 with independent standard laws x, y. So it is |l-| times the win in the
independent model with ratio r' = l+ / |l-|, and (1-r')^2 / r' = (1-r)^2 / (r (1-c^2)).
Part 1 tests the identity on random blends. Part 2 compares the fewest groups found for 90% of the best win in both models (search as in directions_law.py). Part 3, after the fact: r' on the states,
as the sum of the positive over the sum of the negative eigenvalues of the centred form, and the number of equal parts lam (1-r')^2 / (2r') at which the model has its best win if r' < 1, lam = effective directions of the positive part / log 51."""
import json, sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'study'); sys.path.insert(0, 'checks')
from blend_audit import ascend, pencil
def split(r, c):
    s = np.sqrt((1 - r) ** 2 + 4 * r * (1 - c * c)); return (r - 1 + s) / 2, (1 - r + s) / 2
def least(a):
    n, m, r, c, seed = a; rng = np.random.default_rng(seed); z = rng.normal(size=(2, n, m)) / np.sqrt(m); B = z[0]; A = np.sqrt(r) * (c * z[0] + np.sqrt(1 - c * c) * z[1]); K = A @ A.T - B @ B.T; d = np.diag(K); e, V = np.linalg.eigh(K); V = V[:, -10:] * np.sqrt(n)
    W = [np.full(n, 1 / n)] + [.9 * np.eye(n)[g] + .1 / n for g in np.argsort(-d)[:20]]
    for q in np.c_[V, -V].T: s = np.argsort(-q)[:20]; w = np.zeros(n); w[s] = .05; W.append(w)
    F = [ascend(K, w, 4000) for w in W]; v = [w @ K @ w for w in F]; w = F[int(np.argmax(v))]; top = max(v); k = int((w > 1e-6).sum())
    if top <= 0: return None
    while (w > 1e-9).sum() > 1:
        s = np.flatnonzero(w > 1e-9); s = np.delete(s, w[s].argmin()); u = np.zeros(n); u[s] = w[s] / w[s].sum(); u[s] = ascend(K[np.ix_(s, s)], u[s], 2000)
        if u @ K @ u < .9 * top: break
        w = u; k = min(k, int((w > 1e-9).sum()))
    return k, top
if __name__ == '__main__':
    rng = np.random.default_rng(0); worst = 0
    for _ in range(200):
        r, c, n, m = rng.uniform(.05, 2), rng.uniform(-.99, .99), 12, 5; S = np.array([[r, c * np.sqrt(r)], [c * np.sqrt(r), 1]]); L = np.linalg.cholesky(S); D = np.diag([1., -1.]); e, Q = np.linalg.eigh(L.T @ D @ L); z = rng.normal(size=(2, n, m)); ab = np.tensordot(L, z, 1); xy = np.tensordot(Q.T, z, 1); w = rng.dirichlet(np.ones(n)); lp, lm = split(r, c)
        f = lambda t: ((w @ t) ** 2).sum(); worst = max(worst, abs(f(ab[0]) - f(ab[1]) - lp * f(xy[1]) + lm * f(xy[0]))); q = lp / lm; assert abs((1 - q) ** 2 / q - (1 - r) ** 2 / (r * (1 - c * c))) < 1e-9 * (1 + (1 - q) ** 2 / q)
    assert worst < 1e-10; print(f'identity on 200 random blends: largest error {worst:.1e}')
    with Pool(3) as pool:
        for r, c in ((.8, .5), (.8, .9), (.9, .98)):
            lp, lm = split(r, c); q = lp / lm
            for lam in (2, 6):
                n = 400; m = max(1, round(lam * np.log(n))); X = [[z for z in pool.map(least, [(n, m, *t, s) for s in range(16)]) if z] for t in ((r, c), (q, 0.))]
                print(f"r={r} c={c} lam={lam}: r'={q:.3f}; groups for 90%, median {np.median([z[0] for z in X[0]]):.1f} against {np.median([z[0] for z in X[1]]):.1f}; best win {np.median([z[1] for z in X[0]]):.5f} against {lm * np.median([z[1] for z in X[1]]):.5f}", flush=True)
    for cut in (50000, 200000):
        D = json.load(open(f'results/states_{cut}_confirmation.json')); p = np.array(D['prevalence'])
        for v, W in D['versions'].items():
            q, j = [], []
            for x in W['pairs']:
                U, P = pencil(np.array(W['X'][x['A']]), np.array(W['X'][x['B']]), p); n = len(p); C = np.eye(n) - 1 / n; M = U - x['best'] * P; e = np.linalg.eigvalsh(C @ (M + M.T) @ C / 2); a, b = np.maximum(e, 0), np.maximum(-e, 0); t = a.sum() / b.sum(); q.append(t)
                if t < 1: j.append(a.sum() ** 2 / (a ** 2).sum() / np.log(n) * (1 - t) ** 2 / (2 * t))
            print(f"{cut} {v:<6}: r' median {np.median(q):.2f}, quartiles {np.quantile(q, .25):.2f} and {np.quantile(q, .75):.2f}; r' < 1 in {len(j)} of {len(q)}, there equal parts at the best win of the model: median {np.median(j):.2f}, at most 2 in {np.sum(np.array(j) <= 2)}, largest {max(j):.1f}", flush=True)
