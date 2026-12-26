"""Average precision on blends. J(w) = prevalence * AP. Groups are finite calibrated or uncalibrated score laws.
Lower families: (1) uncalibrated, gap of order 1/k; (2) calibrated, gap of order 1/k^2. Also the principal part of the second variation."""
import itertools, sys
import numpy as np

def ap(x, pos, neg):
    """AP of a blend with positive and negative masses at the scores x (ties are flagged together)"""
    o = np.argsort(-x); P, M = np.cumsum(pos[o]), np.cumsum((pos + neg)[o]); return (pos[o] * P / np.maximum(M, 1e-300)).sum() / pos.sum()

def ap_random(x, pos, neg):
    """AP of a calibrated blend when ties are broken at random (also the value for scores without ties)"""
    o = np.argsort(-x); x, m = x[o], (pos + neg)[o]; M = np.r_[0, np.cumsum(m)[:-1]]; A = np.r_[0, np.cumsum(pos[o])[:-1]]
    return (x * (x * m + np.where(M > 0, (A - x * M) * np.log1p(m / np.maximum(M, 1e-300)), 0))).sum() / pos.sum()

def ascent(f, w, S, it=400):
    """maximise f over the face S of the simplex by projected finite-difference Newton-free pair moves"""
    w = w.copy(); best = f(w); step = .25
    while step > 1e-9 and it:
        it -= 1; gain = 0
        for i in S:
            for j in S:
                if i != j and w[j] > 0:
                    v = w.copy(); t = min(step * max(w[j], 1 / len(S)), w[j]); v[i] += t; v[j] -= t; b = f(v)
                    if b > best + 1e-16: best, w, gain = b, v, 1
        if not gain: step /= 2
    return best, w

def fam(n, ap, c=.3, p=.5, z=.125, mz=.04):
    X = np.r_[1, .75 - .5 * np.arange(n) / (n - 1), z, 0]; top = p - z * mz - c * X[1:n + 1]
    G = np.zeros((n, n + 3)); G[:, 0] = top; G[np.arange(n), 1 + np.arange(n)] = c; G[:, n + 1] = mz; G[:, -1] = 1 - G.sum(1); assert G.min() >= 0
    f = lambda w: ap(X, X * (w @ G), (1 - X) * (w @ G)); u = np.full(n, 1 / n); e = 1e-6; gr = np.array([(f(u + e * (np.eye(n)[i] - u)) - f(u - e * (np.eye(n)[i] - u))) / (2 * e) for i in range(n)])
    return lambda w: f(w) - f(u) - gr @ (w - u)

def gap(job):
    """best k-sparse blend against the dense one: all supports for k <= 4, both alternate supports beyond"""
    r, k = job; F = fam(2 * k, (ap, ap_random)[r]); top = -9
    for S in itertools.combinations(range(2 * k), k) if k <= 4 else (range(0, 2 * k, 2), range(1, 2 * k, 2)):
        w = np.zeros(2 * k); w[list(S)] = 1 / k; top = max(top, ascent(F, w, S, 60 if k <= 4 else 20 if k < 32 else 6)[0])
    return r, k, -top

if __name__ == '__main__':
    # (1) uncalibrated: positives at v_i, negatives at u_i < v_i, below u_{i+1}; A = this score, B fixed
    p, al = .5, .5
    def JA(w):
        P0 = p * (1 - al); S = np.cumsum(w[::-1])[::-1]; N = S - w; pos = P0 + p * al * S
        return P0 + (p * al * w * pos / (pos + (1 - p) * al * N)).sum()
    g = lambda s: (p * (1 - al) + p * al * s) / (p * (1 - al) + p * al * s + (1 - p) * al * s)
    s = (np.arange(200000) + .5) / 200000; lim = p * (1 - al) + p * al * g(s).mean(); rows = []
    for k in (1, 2, 4, 8, 16, 32):
        rng = np.random.default_rng(k); lo = min([JA(np.full(k, 1 / k))] + [JA(rng.dirichlet(np.ones(k))) for _ in range(4000)])
        rows.append((lo - lim) / p * k)
    print('uncalibrated family: k * (smallest AP of A over k-sparse blends - dense limit), k=1,2,4,..,32:', np.round(rows, 4))
    # (2) principal part of the second variation of J under calibration: -1/2 int (r/M) H^2 for rough H
    x = np.linspace(0, 1, 4001); base = np.ones(4001) / 4001 * .7; base[-1] += .3
    J = lambda m: ap_random(x, x * m, (1 - x) * m) * (x * m).sum()
    for f in (10, 20, 40):
        H = np.where((x > .3) & (x < .8), np.sin(2 * np.pi * f * (x - .3) / .5) * np.sin(np.pi * (x - .3) / .5)**2, 0); nu = np.r_[H[:-1] - H[1:], H[-1]]; e = 1e-4
        sec = (J(base + e * nu) + J(base - e * nu) - 2 * J(base)) / (2 * e * e); M = np.cumsum(base[::-1])[::-1]; r = np.cumsum((x * base)[::-1])[::-1] / M
        print(f'frequency {f}: second variation / (-1/2 int r H^2 / M) = {sec / (-.5 * (r / M * H * H).mean()):.4f}')
    # (3) calibrated family: Delta = J_B(w) - its linear part at the uniform blend (the linear part is supplied by A)
    from multiprocessing import Pool
    with Pool(4) as pool: R = pool.map(gap, [(r, k) for r in (0, 1) for k in (1, 2, 3, 4, 8, 16, 32)])
    for r, name in enumerate(('ties flagged together', 'ties broken at random')):
        q = [v for v in R if v[0] == r]; print(f'calibrated family, {name}: k * gap', [float('%.3g' % (k * g)) for _, k, g in q], '| k^2 * gap', [float('%.3g' % (k * k * g)) for _, k, g in q])
