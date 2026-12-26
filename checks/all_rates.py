"""The loss of a blend v of groups that the best blend w uses is at most 2 |F_v - F_w|^2 if w has outcome rate 1/2, for all rates of the groups and also if B never wins.
Random calibrated problems with 4 groups and 5 score values. The best blend is searched on every support, a tilt brings its rate to 1/2, and the inequality is tested on random blends and on all pairs and single groups of its support."""
import numpy as np, itertools
from multiprocessing import Pool
from scipy.optimize import minimize
rng = np.random.default_rng(5); K, L = 4, 5
def auc(P, N): return P @ (np.cumsum(N) - N / 2) / (P.sum() * N.sum())
def delta(w, M, s): m = [w @ x for x in M]; return auc(m[1] * s, m[1] * (1 - s)) - auc(m[0] * s, m[0] * (1 - s))
def law(mean, s, sharp):
    q = rng.dirichlet(np.ones(L) * sharp); m = q @ s; t = 0 if m > mean else L - 1; a = (m - mean) / (m - s[t]); q = (1 - a) * q; q[t] += a; return q
def part(seed):
    global rng; rng = np.random.default_rng(seed); done = lost = losing = skipped = 0; worst = 0.
    while done < 25:
        s = np.sort(rng.random(L)); s[0], s[-1] = .002, .998; p = rng.uniform(.03, .97, K); M = [np.array([law(x, s, c) for x in p]) for c in (rng.choice([.3, 1, 4]), rng.choice([.3, 1, 4]))]
        found = []
        for n in range(1, K + 1):                                     # the best blend on every support, then the smallest support that reaches the maximum
            for S in itertools.combinations(range(K), n):
                def full(x): w = np.zeros(K); e = np.exp(x - x.max()); w[list(S)] = e / e.sum(); return w
                for x0 in ([np.zeros(n)] if n == 1 else [np.zeros(n), 2 * rng.normal(size=n)]):
                    r = x0 if n == 1 else minimize(lambda x: -delta(full(x), M, s), x0, method='BFGS', options={'gtol': 1e-10}).x; found.append((delta(full(r), M, s), full(r)))
        t = max(f[0] for f in found); w = next(f[1] for f in found if f[0] > t - 1e-10); S = np.flatnonzero(w); t = delta(w, M, s)
        if len(S) < 2: continue
        if w[S].min() < 1e-3: skipped += 1; continue
        pw = w @ (M[0] @ s); c = (1 - pw) / pw; z = 1 - s + c * s; s2 = c * s / z; T = [x * z for x in M]; size = T[0].sum(1); T = [x / size[:, None] for x in T]; w2 = w * size; w2 /= w2.sum()
        assert abs(w2 @ (T[0] @ s2) - .5) < 1e-9 and abs(delta(w2, T, s2) - t) < 1e-9
        q = lambda v: 2 * (v @ (T[1] @ s2)) * (1 - v @ (T[1] @ s2)) * (delta(v, T, s2) - t)
        slope = max(abs(q(w2 + 1e-4 * (np.eye(K)[g] - w2)) - q(w2 - 1e-4 * (np.eye(K)[g] - w2))) / 2e-4 for g in S); assert slope < 1e-4, slope
        V = [np.eye(K)[g] for g in S]; V += [np.eye(K)[g] * a + np.eye(K)[h] * (1 - a) for g, h in itertools.combinations(S, 2) for a in np.linspace(.05, .95, 19)]
        for _ in range(40): v = np.zeros(K); v[S] = rng.dirichlet(np.ones(len(S))); V.append(v)
        for v in V:
            loss = t - delta(v, T, s2); bound = 2 * ((np.cumsum((v - w2) @ T[1])[:-1] ** 2) * np.diff(s2)).sum(); lost += loss > bound + 1e-6; worst = max(worst, loss / bound if bound > 1e-6 else 0)
        done += 1; losing += t < 0
    return done, losing, skipped, lost, worst
if __name__ == '__main__':
    with Pool(4) as pool: R = pool.map(part, range(4), chunksize=1)
    done, losing, skipped, lost, worst = *(sum(x) for x in list(zip(*R))[:4]), max(x[4] for x in R)
    print(f'{done} problems, B never wins in {losing} of them, rates from 0.03 to 0.97: {skipped} skipped because a weight is nearly 0, {lost} violations, largest loss over bound {worst:.3f}'); assert not lost and losing > 10
