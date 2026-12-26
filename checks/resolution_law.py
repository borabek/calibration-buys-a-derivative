"""Resolution law: scores confined to O(k) intervals of length r have sparsity gap ~ (r^(1+g) + e r^g)/k.

1. Lower family with spacing a = r: exponent of the gap in r at fixed k, by full enumeration.
2. Upper lemmas on disjoint cells of length r that do not fill [0,1].
3. First-order identity at a maximiser: gap(v) = (energy error of B - energy error of A) / (2 p (1-p)).
"""
import itertools, math
import numpy as np
import one_derivative_lower as low

if __name__ == '__main__':
    k = 4; rs = np.array([1 / 128, 1 / 512, 1 / 2048, 1 / 8192])
    for g in (0.0, 0.25, 0.5, 0.75):
        out = {}
        for e in (0.0, 1 / 32):
            v = []
            for r in rs:
                x, h, M, l, q, c, grad = low.family(k, g, e, 0.02, r)
                assert np.linalg.eigvalsh(M)[0] > 0 and 0 < q.min() and q.max() <= 1
                v.append(4 * low.gap(M, q, c, k))
            out[e] = np.array(v)
        s = lambda v: ' '.join('%.3f' % t for t in np.diff(np.log(v)) / np.diff(np.log(rs)))
        print(f'g={g:.2f} exponent in r: calibrated {s(out[0.0])} (law {1 + g:.2f}) | error part {s(out[1 / 32] - out[0.0])} (law {g:.2f})')
    rng = np.random.default_rng(1)
    for g in (0.0, 0.5, 0.9):
        r1 = r2 = 0; kap = 2 * math.gamma(2 + g) * math.cos(math.pi * g / 2)
        for _ in range(300):
            m = int(rng.integers(3, 40)); r = rng.uniform(0.02, 1) / m
            left = np.sort(rng.uniform(0, 1 - m * r, m)) + r * np.arange(m)          # disjoint cells anywhere in [0,1]
            sg = rng.choice([-1, 1], m); t = rng.uniform(.2, .8, m)
            x = np.c_[left, left + t * r, left + r].ravel(); v = (np.c_[1 - t, -np.ones(m), t] * sg[:, None] / m).ravel()
            pts = np.r_[x + 1e-10, x - 1e-10]; d = pts[:, None] - x[None]
            r1 = max(r1, np.abs((np.abs(d)**g * np.sign(d)) @ v).max() / (5 * r**g / m))
            en = -v @ (np.abs(x[:, None] - x[None])**(1 + g)) @ v; r2 = max(r2, en / (kap * r**(1 + g) / m))
        assert r1 <= 1 and r2 <= 1
        print(f'g={g:.2f} disjoint cells: potential/bound {r1:.2f}, energy/bound {r2:.2f}')
    worst = 0; full = 0
    for _ in range(1500):                                          # random calibrated problems, equal prevalence
        K, L = 4, 9; s = np.linspace(0, 1, L); g = rng.uniform(0, 1)
        def laws():
            q = rng.dirichlet(np.ones(L) * .3, K); mu = q @ s
            for i in range(K):                                    # shift the mean to 1/2 with mass at 0 or 1
                t = (0.5 - mu[i]) / ((1 if mu[i] < .5 else 0) - mu[i]); q[i] *= 1 - t; q[i][-1 if mu[i] < .5 else 0] += t
            return q
        A, B = laws(), laws(); A = 0.8 * A.mean(0) + 0.2 * A; D = np.abs(s[:, None] - s[None])**(1 + g)
        Q = 2 * (B @ D @ B.T - A @ D @ A.T)                       # C_g(B) - C_g(A) at prevalence 1/2
        top, w = -9, None                                         # global maximiser, by enumerating all faces
        for r in range(1, K + 1):
            for S in itertools.combinations(range(K), r):
                try: z = np.linalg.solve(Q[np.ix_(S, S)], np.ones(r)); z = z / z.sum()
                except np.linalg.LinAlgError: continue
                if z.min() >= 0 and z @ Q[np.ix_(S, S)] @ z > top: top = z @ Q[np.ix_(S, S)] @ z; w = np.zeros(K); w[list(S)] = z
        S = np.flatnonzero(w > 1e-9)
        if len(S) < 2: continue
        full += 1; v = np.zeros(K); v[S] = rng.dirichlet(np.ones(len(S))); en = lambda X: -((v - w) @ X) @ D @ ((v - w) @ X)
        worst = max(worst, abs((top - v @ Q @ v) - (en(B) - en(A)) / (2 * .25)))
    assert full >= 50 and worst < 1e-10
    print(f'first-order identity: {full} maximisers on two or more groups, largest error {worst:.1e}')
