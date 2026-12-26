"""Checks for the universality theorem (rank metrics under calibration) and for the sample-size theorem.
A(u) = mass of positives among the top fraction u. For a calibrated score with ties at random:
  AP = p/2 + (1/2p) int_0^1 (A(u)/u)^2 du,   int A = E max(S,S')/2."""
import numpy as np
from average_precision import ap, ap_random
rng = np.random.default_rng(0)

def curve(x, m, u):
    """A(u) for a finite calibrated law with masses m at x"""
    o = np.argsort(-x); x, m = x[o], m[o]; return np.interp(u, np.r_[0, np.cumsum(m)], np.r_[0, np.cumsum(x * m)])

# 1. identities
u = (np.arange(400000) + .5) / 400000; worst = [0, 0]
for _ in range(20):
    x, m = rng.random(9), rng.dirichlet(np.ones(9)); p = x @ m; A = curve(x, m, u)
    worst[0] = max(worst[0], abs(ap_random(x, x * m, (1 - x) * m) - (p / 2 + ((A / u)**2).mean() / (2 * p))))
    worst[1] = max(worst[1], abs(A.mean() - .5 * m @ np.maximum.outer(x, x) @ m))
print('identities: largest errors %.1e (AP), %.1e (mean of the curve)' % tuple(worst))

# 2. matching masses and first moments on cells: sup |A_V - A_w| <= largest (cell mass * cell length); and the AP loss with shells
def cells(x, m, cuts): return np.searchsorted(cuts, x, side='right')
def matched(x, m, c):
    """another law with the same mass and mean on every cell: extreme spreading inside each cell"""
    X, W = [], []
    for j in np.unique(c):
        i = c == j; q = m[i].sum(); mu = x[i] @ m[i] / q; lo, hi = x[i].min(), x[i].max()
        if rng.random() < .5 or hi == lo: X += [mu]; W += [q]
        else: X += [lo, hi]; W += [q * (hi - mu) / (hi - lo), q * (mu - lo) / (hi - lo)]
    return np.array(X), np.array(W)
res = []; bad = 0
for n in (8, 16, 32, 64, 128):
    top = 0
    for law in range(6):
        x = np.sort(rng.random(20000))**(1 + law); m = np.full(20000, 1 / 20000); p = x @ m; M = 1 - np.arange(20000) / 20000
        cut = [np.arange(1, n) / n] + [x[np.searchsorted(-M, -2.**-j * np.arange(1, 1 + int(np.ceil(n * 2**(-j / 2)))) / np.ceil(n * 2**(-j / 2)))] for j in range(int(2 * np.log2(n)) + 1)]
        cut = np.unique(np.concatenate(cut)); c = cells(x, m, cut); X, W = matched(x, m, c); q = np.array([m[c == j].sum() * np.ptp(x[c == j]) for j in np.unique(c)]).max()
        v = np.linspace(1e-4, 1, 20001); bad += np.abs(curve(X, W, v) - curve(x, m, v)).max() > q + 1e-12
        top = max(top, abs(ap_random(X, X * W, (1 - X) * W) - ap_random(x, x * m, (1 - x) * m)) * p * n * n)
    res.append(round(float(top), 3))
print('upper bound: violations of the sup bound', bad, '; m^2 * loss in p*AP for m=8..128:', res)

# 3. lower family: B has atoms c at x_i and 1-x_i, A spreads each of them over width a
q = c = .25
def laws(K, a, w, N):
    X = .25 + np.arange(K) / (8 * K); o = a * ((np.arange(N) + .5) / N - .5); f = lambda off, r: (np.r_[1, (X[:, None] + off).ravel(), (1 - X[:, None] - off).ravel(), 0], np.r_[q, np.repeat(w * c / r, r), np.repeat(w * c / r, r), .25])
    return f(np.zeros(1), 1), f(o, N)
def D(K, a, w, N=60):
    """J(A)-J(B) for p*AP with random ties, for AUROC (scaled), and for p*AP with ties flagged together"""
    (xb, mb), (xa, ma) = laws(K, a, w, N); g = lambda x, m: .25 * (lambda o: 2 * ((lambda F: (F * (1 - F))[:-1] @ np.diff(x[o]))(np.cumsum(m[o]))))(np.argsort(x))
    return .5 * (ap_random(xa, xa * ma, (1 - xa) * ma) - ap_random(xb, xb * mb, (1 - xb) * mb)), g(xa, ma) - g(xb, mb), .5 * (ap(xa, xa * ma, (1 - xa) * ma) - ap(xb, xb * mb, (1 - xb) * mb))
for k in (2, 4, 8, 16, 32):
    K = 64 * k; a = 1 / (512 * k); S = []
    for _ in range(300):
        w = np.zeros(K); w[rng.choice(K, k, replace=False)] = rng.dirichlet(np.full(k, rng.choice([1, 10, 1e4]))); S.append(D(K, a, w))
    w = np.zeros(K); w[::64] = 1 / k; S.append(D(K, a, w)); s = np.min(S, 0); d = np.array(D(K, a, np.full(K, 1 / K), 200)); X0 = c * c * a / 6
    assert s[0] >= X0 / (2 * k) and d[0] <= X0 / (4 * k), (s, d, X0)
    print(f'k={k:2d}: k^2 * gap  AP random ties {(s[0] - d[0]) * k * k:.2e} (proved {X0 * k / 4:.1e}), scaled AUROC {(s[1] - d[1]) * k * k:.2e}; k * gap  AP ties together {(s[2] - d[2]) * k:.2e}')

# 4. sample size: null = all groups r=1/4, alternative = one hidden group r=1/4+h
f = lambda r: r - r * r; eta = .02; h = 4 * eta; assert f(.25 + h) - f(.25) >= eta
for K in (10, 100, 1000):
    out = []
    for mult in (.25, 1, 4, 16):                                   # best single statistic: largest count of extreme scores over groups
        n = int(mult * np.log(K) / (16 * h * h)) + 1; T0 = rng.binomial(n, .5, (4000, K)).max(1); T1 = np.maximum(rng.binomial(n, .5, (4000, K - 1)).max(1), rng.binomial(n, .5 + 2 * h, 4000))
        out.append(round(float(min((T0 >= t).mean() + (T1 < t).mean() for t in np.unique(np.r_[T0, T1]))), 2))
    print(f'K={K}: total error of the scan test at n = 1/4, 1, 4, 16 times log(K)/(16 h^2):', out)
