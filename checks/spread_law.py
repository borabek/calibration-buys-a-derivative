"""The spread law and the shares law, tested.

1. Explicit orders r -> j r mod p: the smallest eigenvalue of the sum of the squared partial sums is at least (J+1)^2 / (4 pi^2).
2. Lower bound of the spread law: groups that differ inside m cells only. The least squared distance of k groups is bounded below by
   the eigenvalue bound and is compared with min(s^2/k, s/k^2).
3. Upper bound of the spread law: the number of cells that the proof needs, divided by k, stays bounded over random and structured families.
4. Uneven shares: the form with multipliers and random orders against min_i [ (m_1+..+m_i)^2 + n (m_{i+1}^2+..) ].
"""
import sys
import numpy as np

rng = np.random.default_rng(20261224)
bad = 0


def form(order):
    """Matrix of the sum of squares of centred partial sums along an order."""
    p = len(order)
    P = np.zeros((p, p)); P[np.arange(p), order] = 1
    L = np.tril(np.ones((p, p)), -1) @ P
    L = L - L.mean(0)
    return L.T @ L


def low(M):
    p = len(M); Q = np.eye(p) - 1 / p
    return np.sort(np.linalg.eigvalsh(Q @ M @ Q))[1]


print("explicit orders")
for p in (31, 61, 101):
    M = np.zeros((p, p)); least = 9e9
    for J in range(1, p):
        M += form((J * np.arange(p)) % p)
        r = low(M) / ((J + 1) ** 2 / (4 * np.pi ** 2)); least = min(least, r)
    bad += least < 1
    print(f"  p={p}: eigenvalue over bound at least {least:.2f} for all J < p")

print("lower bound of the spread law")
for k in (10, 20):
    p = next(q for q in range(2 * k, 9 * k) if all(q % d for d in range(2, q)))
    for m in (1, 2, 5, k, 4 * k):
        M = sum(form(((j % (p - 1) + 1) * np.arange(p)) % p) for j in range(m))
        lam = low(M)
        dist = lam * ((p - k) / p ** 2) / (m ** 3 * p)      # squared distance, at least
        one = np.zeros(p); one[0] = 1; z = one - 1 / p
        s2 = max((np.eye(p)[g] - 1 / p) @ M @ (np.eye(p)[g] - 1 / p) for g in range(p)) / (m ** 3 * p)
        s = np.sqrt(s2); law = min(s2 / k, s / k ** 2)
        bad += not 1e-3 < dist / law < 1.5
        print(f"  k={k} m={m}: spread {s:.4f}, distance over law at least {dist / law:.3f}")

print("cells of the upper bound")
T = 6000


def family(kind, n):
    x = np.linspace(0, 1, T, endpoint=False)
    F = np.zeros((n, T))
    if kind == "points":
        for g in range(n): F[g] = x >= rng.random()
    elif kind == "steps":
        m = rng.integers(2, 40)
        for g in range(n): F[g] = np.searchsorted(np.sort(rng.random(m)), x) / m
    elif kind == "cells":
        m = rng.integers(2, 60); base = np.floor(x * m) / m; u = rng.random((n, m)); c = (x * m).astype(int); f = x * m - c
        for g in range(n): F[g] = base + (f >= u[g, c]) / m
    elif kind == "steep":                          # long flat pieces between short steep ones
        m = rng.integers(2, 12); e = np.sort(rng.random(m)); w = 10.0 ** -rng.integers(1, 4)
        for g in range(n):
            y = np.zeros(T)
            for a in e: y += np.clip((x - a - w * rng.random()) / w, 0, 1) if rng.random() < .8 else x >= rng.random()
            F[g] = y / m
    elif kind == "geometric":
        for g in range(n): F[g] = x >= 1 - 2.0 ** -(rng.random() * 9)
    return F


worst = 0
for kind in ("points", "steps", "cells", "steep", "geometric"):
    top = 0
    for _ in range(8):
        n = 150; F = family(kind, n); Fw = F.mean(0); d = F - Fw
        s = np.sqrt((d ** 2).mean(1).mean())
        for k in (10, 30, 100):
            if s < 1 / k: continue
            tau = s / k ** 2
            c1 = np.concatenate([np.zeros((n, 1)), np.cumsum(d, 1)], 1) / T
            c2 = np.concatenate([[0], np.cumsum((d ** 2).mean(0))]) / T
            t, cells = 0, 0
            while t < T:
                e = np.arange(t + 1, T + 1)
                var = c2[e] - c2[t] - ((c1[:, e] - c1[:, [t]]) ** 2).mean(0) / ((e - t) / T)
                ok = (var <= tau) & (Fw[e - 1] - Fw[t] <= 1 / k)
                step = len(e) if ok.all() else max(1, int(np.argmin(ok)))
                t += step; cells += 1
            top = max(top, cells / k)
    worst = max(worst, top)
    print(f"  {kind}: at most {top:.2f} k cells")
bad += worst > 4

print("uneven shares")
lo, hi = 9e9, 0
p = 61
for shape in range(14):
    J = [5, 30, 200][shape % 3]
    m = [np.ones(J), 1 / np.arange(1, J + 1), 1 / np.arange(1, J + 1) ** .5, .8 ** np.arange(J), np.r_[1, np.full(J - 1, .05)], np.r_[1, np.full(J - 1, .2)], 1 / np.arange(1, J + 1) ** 2][shape % 7]
    m = np.sort(m)[::-1]
    phi = min(m[:i].sum() ** 2 + p * (m[i:] ** 2).sum() for i in range(J + 1))
    val = low(sum(a ** 2 * form(rng.permutation(p)) for a in m))
    lo, hi = min(lo, val / phi), max(hi, val / phi)
print(f"  smallest eigenvalue over the law between {lo:.3f} and {hi:.3f}, for 14 sets of shares")
bad += lo < 0.02 or hi > 2
print("ok" if not bad else f"{bad} problems")
sys.exit(1 if bad else 0)
