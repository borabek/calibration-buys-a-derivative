"""Tests Proposition prop:common: for every k some family defeats every choice of k common levels.

The groups are n = q k + floor(k/2) equal points. Part 1: the identity for the squared distance and the statement on parities, exact.
Part 2: the step on phases on random blends and levels, and the bound for blends with one level in every gap. Part 3: least law over the matched blends, with a search over all levels.
Values are 12 k^2 times the mean squared distance, so the conjecture is the number 1."""
import itertools, math, random, sys, time
from fractions import Fraction as Q
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog


def excess(n, k, sel, v, c, t):
    """Sum of (D - c - t)^2 over the heights, directly and by the gaps between the selected points. The mass unit is 1/n."""
    x = [Q(-1)] * n
    for p, a in zip(sel, v): x[p] += a
    D = [d - c for d in itertools.accumulate(x)]; r = Q(n, k); direct = sum((d - t) ** 2 for d in D); m = len(sel); s = [(sel[(j + 1) % m] - sel[j] - 1) % n + 1 for j in range(m)]
    mid = [D[sel[j]] - Q(s[j] - 1, 2) for j in range(m)]; X = sum((a - r) ** 2 * (a + 2 * r) / 12 + a * (b - t) ** 2 for a, b in zip(s, mid)) + (r ** 3 * (m - k) + 3 * r * r * (n - r * m)) / 12
    assert direct == X + n * (r * r - 1) / 12; return X, s, mid


def part1():
    random.seed(20261230)
    for _ in range(3000):
        k = random.randint(2, 6); n = random.randint(2 * k, 9 * k); m = random.randint(1, k); a = [random.randint(1, 20) for _ in range(m)]; v = [Q(x * n, sum(a)) for x in a]
        excess(n, k, sorted(random.sample(range(n), m)), v, Q(random.randint(-20, 20), 7), Q(random.randint(-20, 20), 9))
    for k in range(2, 13):  # integers s with mean r, integers m with m + s odd, any centre T
        b = k // 2; f = Q(b, k)
        for T in (Q(i, 24) for i in range(49)):
            g = [min((m - T) ** 2 for m in range(-6, 8) if (m + s) % 2) for s in range(-3, 6)]; least = {0: Q(0)}
            for _ in range(k):
                new = {}
                for tot, c in least.items():
                    for i, s in enumerate(range(-3, 6)):
                        z = c + (s - f) ** 2 + g[i]
                        if z < new.get(tot + s, 10 ** 9): new[tot + s] = z
                least = new
            assert least[b] >= 2 * k * f * (1 - f)
    return 'identity: 3000 random blends, exact; parities: k = 2 to 12, exact'


def part2():
    """Random blends of k points near an even one, with a level inside the first point at the fraction tau, and all sets of k levels they match.
    With u = (sigma + d + 1) / r (sigma: deviation of the blend, d: deviation of the levels from even ones) the phases of the levels
    lie within 3 u of tau if tau is at least 3 u away from 0 and 1. Without this condition the claim is false, which the test also shows."""
    rng = np.random.default_rng(20261230); worst = edge = 0; count = near = 0
    while count < 4000:
        k = rng.integers(2, 6); n = int(rng.integers(20, 200)) * k + k // 2; r = n / k; dev = rng.choice([0, 1, 3, 8]); sel = np.round(np.arange(k) * r + rng.normal(0, dev, k)).astype(int) % n
        if len(set(sel)) < k: continue
        sel = np.sort(sel); v = r + rng.normal(0, dev + 1e-3, k); v *= n / v.sum(); s = np.r_[np.diff(sel), sel[0] + n - sel[-1]]; tau = rng.random() if rng.random() < .8 else rng.choice([0, 1]) + rng.choice([-1, 1]) * rng.random() * 3 / r
        if not 0 < tau < 1: continue
        zero = []; h = sel[0] + tau + (1 - tau) * v[0]  # all other places where the difference has the same value
        for j in range(k):
            lo, hi = sel[j] + 1, sel[j] + s[j]
            if lo <= h <= hi: zero.append((h, h % 1))
            if j < k - 1:
                a = (hi - h) / v[j + 1]
                if 0 < a < 1: zero.append((hi + a, a))
                h += v[j + 1]
        sigma = max(abs(s - r).max(), abs(v - r).max())
        for x in itertools.combinations(sorted(zero), k - 1):
            d = abs(np.diff([sel[0] + tau, *[y[0] for y in x], sel[0] + tau + n]) - r).max(); u = (sigma + d + 1) / r
            if d > r / 4: continue
            W = max(abs((y[1] - tau + .5) % 1 - .5) for y in x) / u
            if min(tau, 1 - tau) >= 3 * u: worst = max(worst, W); count += 1
            else: edge = max(edge, W); near += 1
    assert worst < 3 < edge; return f'phases: {count} cases away from the ends, spread at most {worst:.2f} u; {near} cases near an end, up to {edge:.1f} u, so the two cases of the proof are needed'


def part2b():
    """Blends with one level in every gap and levels of one common phase: the lower bound for the excess, exact."""
    random.seed(20261231); count = 0; least = 9
    while count < 4000:
        k = random.randint(2, 7); q = random.randint(4, 40); b = k // 2; n = q * k + b; r = Q(n, k); f = Q(b, k); al = Q(random.randint(0, 24), 24)
        s = [q + random.choice([0, 0, 1, 1, -1, 2]) for _ in range(k - 1)]; s.append(n - sum(s))
        if abs(s[-1] - r) > 3: continue
        sel = [sum(s[:j]) for j in range(k)]; lev = [sel[j] + 1 + (s[j] - 1) // 2 + random.choice([-1, 0, 0, 1]) + al for j in range(k)]
        if any(not sel[j] + 1 <= lev[j] <= sel[j] + s[j] for j in range(k)): continue
        v = [lev[j] - lev[j - 1] + (n if j == 0 else 0) for j in range(k)]
        if min(v) <= 0: continue
        _, gaps, mid = excess(n, k, sel, v, Q(0), Q(0)); t = sum(a * m for a, m in zip(gaps, mid)) / n; X = excess(n, k, sel, v, Q(0), t)[0]; dev = max(abs(a - r) for a in s)
        low = r / 4 * (1 - dev / r) * 2 * k * f * (1 - f); assert X >= low; least = min(least, X / low); count += 1
    for k in range(2, 13):  # the law without common levels: one blend and its rotations, below 1
        for q in range(2, 12):
            b = k // 2; n = q * k + b; r = Q(n, k); f = Q(b, k); s = [q + 1] * b + [q] * (k - b); random.shuffle(s); v = [Q(s[j - 1] + s[j], 2) for j in range(k)]; sel = [sum(s[:j]) for j in range(k)]; mid = excess(n, k, sel, v, Q(0), Q(0))[2]
            X = excess(n, k, sel, v, Q(0), mid[0])[0]; assert len(set(mid)) == 1 and X == k * r * f * (1 - f) / 4 + k * f * (1 - f) * (1 - 2 * f) / 12 and 1 - 1 / r ** 2 + 12 * X / (k * r ** 3) < 1
    return f'one level in every gap, one phase: {count} blends, exact, excess at least {float(least):.3f} times the bound'


def least_law(n, k, lam, I):
    """Least mean over the laws with mean w on the blends of k points that match the levels lam (unit 1/n)."""
    lam = np.sort(lam % n); q = np.floor(lam + 1e-12).astype(int); g = np.arange(n)[:, None]; T = np.where(g < q, 1., np.where(g == q, lam - q, 0.)); F = np.triu(np.ones((n, n)))
    A = np.vstack([np.ones(n), (T[:, 1:] - T[:, :1]).T]); b = np.r_[1, (lam[1:] - lam[0]) / n]; B = np.swapaxes(A.T[I], 1, 2); ok = np.abs(np.linalg.det(B)) > 1e-10
    if not ok.any(): return 99.
    x = np.linalg.solve(B[ok], np.broadcast_to(b[:, None], (ok.sum(), k, 1)))[..., 0]; g = (x > -1e-9).all(1); V = np.zeros((g.sum(), n)); np.put_along_axis(V, I[ok][g], x[g], 1)
    if not len(V): return 99.
    e = V @ F - np.arange(1, n + 1) / n; r = linprog((e ** 2).mean(1) - e.mean(1) ** 2, A_eq=V.T, b_eq=np.full(n, 1 / n), bounds=(0, None), method='highs'); return 12 * k * k * r.fun if r.status == 0 else 99.


def search(a):
    n, k, seed, secs = a; rng = np.random.default_rng(seed); I = np.array(list(itertools.combinations(range(n), k))); best = 99; end = time.time() + secs
    while time.time() < end:
        L = rng.random() * n + np.arange(k) * n / k + rng.normal(0, .4, k) if rng.random() < .7 else rng.random(k) * n
        if rng.random() < .4: L = np.round(L) + rng.choice([0, rng.random()]) + 1e-9
        v = least_law(n, k, L, I); s = .3
        while s > .01 and time.time() < end:
            M = L + s * rng.normal(size=k) * (rng.random(k) < .7); u = least_law(n, k, M, I)
            if u < v - 1e-9: L, v, s = M, u, s * 1.2
            else: s *= .85
        best = min(best, v)
    return n, k, best


if __name__ == '__main__':
    t0 = time.time(); print(part1(), flush=True); print(part2(), flush=True); print(part2b(), flush=True)
    cases = [(5, 2), (9, 2), (13, 2), (7, 3), (10, 3), (13, 3), (10, 4), (14, 4), (12, 5), (15, 6)]
    with Pool(5) as p: out = p.map(search, [(n, k, s, 7 if k < 5 else 14) for n, k in cases for s in range(3)], chunksize=1)
    for n, k in cases:
        b = min(x[2] for x in out if x[:2] == (n, k)); f = (n % k) / k; assert b > 1
        print(f'k={k}, {n} points: least value found over all levels {b:.4f}; for large n it is 1 + c k^2/n^2 with c >= {6 * f * (1 - f) - 1:.3f}, which would be {1 + (6 * f * (1 - f) - 1) * k * k / n / n:.4f}', flush=True)
    print(f'no violation ({time.time() - t0:.0f} s)')
