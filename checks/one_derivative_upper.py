"""Checks for the upper bound of the one-derivative law, and a direct check of the lower family.

1. Potential lemma: if nu has zero mass and zero first moment on every cell, and both parts have
   mass <= M on cells of length <= L, then  sup |phi * nu| <= (2^(1+g) + g 2^(1-g)) M L^g.
2. Energy lemma: with M = L = 1/m,  -I(nu)/2 <= (kappa/2) 2^(-g) m^-(2+g),  kappa = 2 Gamma(2+g) cos(pi g/2).
3. The quadratic formula used in one_derivative_lower.py against a direct positive-negative average.
"""
import math
import numpy as np
import one_derivative_lower as low

def moment_matched(rng, m):
    """Two laws on [0,1] agreeing in mass and mean on every cell. Atoms are pushed to extreme shapes."""
    cuts = np.linspace(0, 1, m + 1); x, v = [], []
    style = rng.integers(4)
    for j in range(m):
        a, b = cuts[j], cuts[j + 1]; mass = 1 / m
        t = 0.5 if style < 2 else rng.uniform(0.1, 0.9)
        sign = {0: 1, 1: (-1)**j, 2: rng.choice([-1, 1]), 3: 1}[int(style)]
        x += [a, a + t * (b - a), b]; v += [sign * mass * (1 - t), -sign * mass, sign * mass * t]
    return np.array(x), np.array(v)

if __name__ == '__main__':
    rng = np.random.default_rng(0)
    for g in (0.0, 0.25, 0.5, 0.75, 0.9):
        K = 2**(1 + g) + g * 2**(1 - g); kap = 2 * math.gamma(2 + g) * math.cos(math.pi * g / 2); r1 = r2 = 0
        for _ in range(150):
            m = int(rng.integers(3, 40)); x, v = moment_matched(rng, m)
            s = np.concatenate([x + 1e-9, x - 1e-9, rng.uniform(0, 1, 200)])
            d = s[:, None] - x[None]; pot = (np.abs(d)**g * np.sign(d)) @ v
            r1 = max(r1, np.abs(pot).max() * m**(1 + g) / K)
            e = -0.5 * v @ (np.abs(x[:, None] - x[None])**(1 + g)) @ v
            assert e >= -1e-12; r2 = max(r2, e * m**(2 + g) / (kap / 2 * 2**-g))
        assert r1 <= 1 and r2 <= 1
        print(f'g={g:.2f} potential lemma: largest/bound {r1:.2f} | energy lemma: largest/bound {r2:.2f} | 150 matched pairs')
    for g, N in ((0.0, 400), (0.25, 400), (0.25, 1600), (0.5, 400), (0.75, 400)):
        k, e = 2, 1 / 32; x, h, M, l, q, c, grad = low.family(k, g, e, 0.02); n = 2 * k
        t = (np.arange(4 * N) + 0.5) / N - 2                 # midpoints on the wide hat
        S, P, Q = [], [], []
        for i in range(n):
            r = 1 - q[i]; s, pos, neg = [0.0, 0.5, 1.0], [0.0, r / 4, r / 4], [r / 4, r / 4, 0.0]
            for centre in (x[i], 1 - x[i]):
                sc = centre + h * t; b = q[i] / 2 * low.wide(t) / N; de = q[i] / 2 * e * low.slope(t) / N
                s += list(sc); pos += list(sc * b + de); neg += list((1 - sc) * b - de)
            S.append(np.array(s)); P.append(np.array(pos)); Q.append(np.array(neg))
            assert P[-1].min() >= -1e-15 and Q[-1].min() >= -1e-15 and abs(P[-1].sum() - 0.5) < 1e-9
        phi = lambda d: np.abs(d)**g * np.sign(d)
        B = np.array([[P[i] @ phi(S[i][:, None] - S[j][None]) @ Q[j] for j in range(n)] for i in range(n)])
        F = lambda m: -l @ m - m @ M @ m
        wstar = c / q; worst = 0
        for w in [np.eye(n)[0], np.r_[.5, .5, 0, 0], np.r_[0, .3, 0, .7]]:
            direct = wstar @ B @ wstar - w @ B @ w; formula = F(wstar * q) - F(w * q)
            worst = max(worst, abs(direct - formula) / abs(direct))
        assert worst < 2e-3 and (N < 1600 or worst < 2e-4)          # must shrink as the grid is refined
        print(f'g={g:.2f} nodes {N}: lower family, direct pair average against the formula, relative difference {worst:.1e}')
