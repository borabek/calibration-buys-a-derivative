"""Moment lemma for rare outcomes on random measures, and the exact two-group examples for precision and F1."""
from fractions import Fraction as F
import numpy as np
rng = np.random.default_rng(0); top = [0, 0]
for _ in range(20000):
    n = rng.integers(2, 9); g = rng.choice([0, .3, .6, .9]); s = rng.uniform(0, 1, n)**rng.choice([1, 4, 12]); v = rng.normal(size=n); v[-1] = -v[:-1].sum(); d = s[:, None] - s[None]
    M1, Mg = abs(v) @ s, abs(v) @ (s**g if g else np.ones(n)); top[0] = max(top[0], -(v @ abs(d)**(1 + g) @ v) / (6 * M1 * Mg)); top[1] = max(top[1], np.abs((np.sign(d) * abs(d)**g) @ v).max() / (2 * Mg))
print('moment lemma, largest ratio to the bound: energy %.3f, sup %.3f' % tuple(top)); assert max(top) <= 1
T = {'precision': (((F(1, 5), F(1, 4)), (F(1, 10), F(1, 2))), ((F(2, 5), F(1, 2)), (F(1, 20), F(1, 4)))), 'F1': (((F(2, 5), F(1, 2)), (F(1, 4), F(3, 4))), ((F(1, 2), F(3, 4)), (F(1, 5), F(1, 2))))}
for name, (A, B) in T.items():
    f = (lambda t, n: t / n) if name == 'precision' else (lambda t, n: 2 * t / (n + F(1, 2))); assert all(0 <= t <= F(1, 2) and 0 <= n - t <= F(1, 2) for M in (A, B) for t, n in M)
    mix = lambda M: f((M[0][0] + M[1][0]) / 2, (M[0][1] + M[1][1]) / 2); print(name, 'groups', [str(f(*x)) for x in A], [str(f(*x)) for x in B], 'equal blend', mix(A), mix(B))
