"""How many groups does the random model need? Win |a_v|^2 - |b_v|^2, a_g and b_g normal in m directions with variances r/m and 1/m, no fixed laws, lam = m / log n.
Proved: a blend with a positive win has at least (1-r)^2 lam / 256 groups, and 10 (1+lam) / (r eta) groups reach the share 1 - eta of the best win.
Measured: the fewest groups found that reach 90% of the best win found, by local search on nested supports. This is an upper bound for the true number up to the quality of the search.
Part 2, after the fact: effective number of directions of the concave part in the comparisons of 51 states, (trace)^2 / trace of the square, with log 51 = 3.9, and the similarity of the forms of the two scores
(cosine of the centred matrices, 1 if both vary alike from state to state; one random relabelling of the states of one score per comparison)."""
import json, sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'study')
from blend_audit import ascend, pencil
def one(a):
    n, m, r, seed = a; rng = np.random.default_rng(seed); A = rng.normal(size=(n, m)) * np.sqrt(r / m); B = rng.normal(size=(n, m)) / np.sqrt(m); K = A @ A.T - B @ B.T; d = np.diag(K)
    dirs = rng.normal(size=(20, m)); W = [np.full(n, 1 / n)] + [.9 * np.eye(n)[g] + .1 / n for g in np.argsort(-d)[:20]]
    for e in dirs: s = np.argsort(-A @ e)[:20]; w = np.zeros(n); w[s] = .05; W.append(w)
    F = [ascend(K, w, 4000) for w in W]; v = [w @ K @ w for w in F]; w = F[int(np.argmax(v))]; top = max(v); least = int((w > 1e-6).sum())
    if top <= 0: return None
    while (w > 1e-9).sum() > 1:                       # drop the smallest weight, climb again on the rest
        s = np.flatnonzero(w > 1e-9); s = np.delete(s, w[s].argmin()); u = np.zeros(n); u[s] = w[s] / w[s].sum(); x = ascend(K[np.ix_(s, s)], u[s], 2000); u[s] = x
        if u @ K @ u < .9 * top: break
        w = u; least = min(least, int((w > 1e-9).sum()))
    assert least >= (1 - r) ** 2 * m / np.log(n) / 256 and top <= (A ** 2).sum(1).max(); return least, top
if __name__ == '__main__':
    with Pool(4) as pool:
        for r in (.25, .5):
            for lam in (1, 2, 4, 8, 16):
                row = []
                for n in (100, 400, 1600):
                    m = max(1, round(lam * np.log(n))); x = [z for z in pool.map(one, [(n, m, r, s) for s in range(12)]) if z]; row.append(f'n={n}: ' + (f'{np.median([z[0] for z in x]):4.1f} groups, win times lam {np.median([z[1] for z in x]) * lam:.2f}' if x else 'no win') + f' ({len(x)} of 12)')
                print(f'r={r} lam={lam:2d}: ' + ' | '.join(row), flush=True)
    for cut in (50000, 200000):
        D = json.load(open(f'results/states_{cut}_confirmation.json')); p = np.array(D['prevalence'])
        for v, W in D['versions'].items():
            E, R, Z = [], [], []; rng = np.random.default_rng(0); cos = lambda a, b: (a * b).sum() / np.sqrt((a * a).sum() * (b * b).sum())
            for q in W['pairs']:
                U, P = pencil(np.array(W['X'][q['A']]), np.array(W['X'][q['B']]), p); n = len(p); C = np.eye(n) - 1 / n; M = U - q['best'] * P; e = np.linalg.eigvalsh(C @ (M + M.T) @ C / 2); e = -np.minimum(e, 0); E.append(e.sum() ** 2 / (e ** 2).sum()); a, b = [C @ (X + X.T) @ C for X in (np.array(W['X'][q[k]]) for k in 'AB')]; R.append(cos(a, b)); s = rng.permutation(n); Z.append(cos(a, b[np.ix_(s, s)]))
            print(f'{cut} {v:<6}: effective directions of the concave part, median {np.median(E):.1f}, from {min(E):.1f} to {max(E):.1f}; similarity of the two scores, median {np.median(R):.2f}, least {min(R):.2f}, after relabelling at most {max(Z):.2f}', flush=True)
