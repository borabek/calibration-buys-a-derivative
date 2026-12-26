"""Lower-bound family for the one-derivative law, checked numerically.

2k groups, prevalence 1/2. Group i spreads mass q_i over two mirrored hats of half-width 2h
around x_i and 1-x_i, and puts the rest on the fixed law omega = (1/4, 1/2, 1/4) at 0, 1/2, 1. Its calibration error is a discordant
perturbation  -> conditional rate minus score = e * h * (narrow hat)' / (wide hat).
In the variables m_i = w_i q_i the scaled concordance is an exact quadratic
    F(m) = F0 - l.m - m.M.m,
and q is chosen so that the equal vector m = c*1 is stationary. The script checks
  * q_i in (0,1], conditional rates in [0,1], calibration error at most e
  * the symmetric part of M is positive definite, so m = c*1 is the global maximiser
  * the exact gap to the best k-sparse blend, by enumerating supports
and prints the local decay exponent of the gap.
"""
import itertools, sys
import numpy as np

U, W = np.polynomial.legendre.leggauss(48)
U, W = (U + 1) / 2, W / 2

def hat(t, r):
    return np.maximum(0, 1 - np.abs(t) / r) / r

def cross(f, g, breaks, grid=24):
    """Density of s - s' for profiles f(s), g(s'), as nodes and weights at scale h = 1."""
    x, wx = np.polynomial.legendre.leggauss(grid)
    def dens(t):
        out = np.zeros_like(t)
        for i, ti in enumerate(t):
            cuts = np.unique(np.clip(np.concatenate([[-2, 0, 2], np.array([-2., -1, 0, 1, 2]) - ti]), -2, 2))
            for a, b in zip(cuts[:-1], cuts[1:]):
                y = (a + b) / 2 + (b - a) / 2 * x
                out[i] += (b - a) / 2 * wx @ (f(ti + y) * g(y))
        return out
    T, V = [], []
    for a, b in zip(breaks[:-1], breaks[1:]):
        if a == 0:                       # power substitution removes the singularity of |t|^gamma at 0
            t = b * U**10; w = b * 10 * U**9 * W
        else:
            t = a + (b - a) * U; w = (b - a) * W
        T.append(t); V.append(w * dens(t))
    return np.concatenate(T), np.concatenate(V)

wide = lambda t: hat(t, 2.0)
narrow = lambda t: hat(t, 1.0)
slope = lambda t: np.where(np.abs(t) < 1, -np.sign(t), 0.0)          # derivative of the narrow hat
BB = cross(wide, wide, [0., 1, 2, 3, 4])                               # even density
SB = cross(slope, wide, [0., 1, 2, 3])                                 # odd density

def even_avg(fun, d, h):
    t, v = BB; return sum(v * (fun(d + h * t) + fun(d - h * t)))
def odd_avg(fun, d, h):
    t, v = SB; return sum(v * (fun(d + h * t) - fun(d - h * t)))

def one_avg(fun, x, h):
    """average of fun over the wide hat, and h * integral of fun against the derivative of the narrow hat"""
    t = np.concatenate([2 * U - 2, 2 * U]); w = 2 * np.concatenate([W, W])
    s = np.concatenate([U - 1, U]); ws = np.concatenate([W, W])
    return sum(w * wide(t) * fun(x + h * t)), sum(ws * slope(s) * fun(x + h * s))

def family(k, gamma, e, c0, a=None):
    n = 2 * k; a = a or 1 / (16 * n); h = a / 8
    x = 3 / 8 + a * np.arange(n)
    ker = lambda t: np.abs(t)**(1 + gamma)
    phi = lambda t: np.abs(t)**gamma * np.sign(t)
    near = lambda d: abs(d) < 1e-12
    I = np.empty((n, n)); T = np.empty((n, n))
    cache = {}
    def ev(d):
        key = round(abs(d) / a, 6)
        if key not in cache: cache[key] = (even_avg(ker, abs(d), h), odd_avg(phi, abs(d), h))
        return cache[key]
    for i in range(n):
        for j in range(n):
            same, mirror = ev(x[i] - x[j]), ev(1 - x[i] - x[j])
            I[i, j] = (same[0] + mirror[0]) / 2                       # pair measure against pair measure
            T[i, j] = e * (same[1] + mirror[1]) / 2
    u = lambda s: ker(s) / 4 + ker(s - 0.5) / 2 + ker(1 - s) / 4
    g = lambda s: phi(s) / 4 + phi(s - 0.5) / 2 + phi(s - 1) / 4
    Iom = 1 / 8 + 2**-(2 + gamma)
    one = np.array([one_avg(u, xi, h) for xi in x])[:, 0]
    A = e * np.array([(one_avg(g, xi, h)[1] + one_avg(g, 1 - xi, h)[1]) / 2 for xi in x])
    # F(m) = I(mu_m)/2 + T(m), with mu_m = omega + sum m_i (pair_i - omega) and I(omega) = Iom
    lin = (one - Iom) + A
    J = 0.5 * (I - one[:, None] - one[None, :] + Iom)
    Q = J + T - A[:, None]                                             # quadratic form in m
    M = -(Q + Q.T) / 2; l = -lin
    c = c0 / k; grad = l + 2 * c * M.sum(1)
    q = c * grad.sum() / grad
    return x, h, M, l, q, c, grad

def gap(M, q, c, k):
    """max over supports of size k of  -(m-c).M.(m-c)  subject to sum m/q = 1 and m >= 0, negated."""
    n = len(q); best = np.inf
    a = 1 / q; m0 = np.full(n, c)
    for S in itertools.combinations(range(n), k):
        S = list(S); N = [i for i in range(n) if i not in S]
        # minimise (m-m0)M(m-m0) with m_N = 0:  KKT system on S
        K = np.zeros((k + 1, k + 1)); K[:k, :k] = 2 * M[np.ix_(S, S)]; K[:k, k] = K[k, :k] = a[S]
        rhs = np.append(2 * M[S] @ m0, 1.0)
        m = np.zeros(n); m[S] = np.linalg.solve(K, rhs)[:k]
        d = m - m0; best = min(best, d @ M @ d)                        # sign constraints dropped: a lower bound on the gap
    return best

if __name__ == '__main__':
    gammas = [float(t) for t in sys.argv[1].split(',')]; ks = [2, 3, 4, 5, 6, 7, 8]
    for gamma in gammas:
        res = {}
        for e in (0.0, 1 / 32):
            out = []
            for k in ks:
                x, h, M, l, q, c, grad = family(k, gamma, e, 0.02)
                lam = np.linalg.eigvalsh(M)[0]
                assert lam > 0, ('not concave', gamma, e, k, lam)
                assert 0 < q.min() and q.max() <= 1, ('mass', q.min(), q.max())
                assert 4 * e <= x[0] - 2 * h                           # conditional rates stay in [0,1]
                out.append(4 * gap(M, q, c, k))
            res[e] = np.array(out)
        rates = lambda v: ' '.join('%.2f' % t for t in np.diff(np.log(v)) / np.diff(np.log(ks)))
        print(f'gamma={gamma:.2f}  calibrated: exponents {rates(res[0.0])}  (law {-(2 + gamma):.2f})')
        print(f'            error part: exponents {rates(res[1 / 32] - res[0.0])}  (law {-(1 + gamma):.2f})')
        print('            gap at e=0   ', ' '.join('%.2e' % v for v in res[0.0]))
        print('            gap at e=1/32', ' '.join('%.2e' % v for v in res[1 / 32]))
