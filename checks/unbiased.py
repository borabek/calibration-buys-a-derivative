"""Tests Proposition prop:unbiased (near is the same as unbiased) and two routes to Conjecture conj:circle that fail.

Part 1: random families, up to a constant. r(w) is the least mean of the squared distance over laws on blends of k groups with
mean w. With x from the proof, every blend of k groups of x must keep the squared distance r(w) from x.
Part 2: match the levels at one shift and take the vertex that is best for the linear majorant of the squared distance.
Part 3: match the levels at one shift and take the best law on the matched blends with mean w.
All numbers are multiplied by 12 k^2, so the conjecture is the number 1."""
import itertools, time
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261227)
subsets = lambda n, r: np.array(list(itertools.combinations(range(n), r)))


def gram(M, ln):
    X = np.cumsum(M, 1); X = X - (X @ ln)[:, None]
    return (X * ln) @ X.T


def stationary(G, lam, k):
    """On every face of at most k groups: the minimiser of v'Gv - lam.v, if it lies in the face. Blends and values."""
    n = len(lam); out = []
    for r in range(1, k + 1):
        I = subsets(n, r); A = np.zeros((len(I), r + 1, r + 1)); A[:, :r, :r] = 2 * G[I[:, :, None], I[:, None, :]] + 1e-12 * np.eye(r); A[:, :r, r] = A[:, r, :r] = 1
        x = np.linalg.solve(A, np.concatenate([lam[I], np.ones((len(I), 1))], 1)[..., None])[:, :r, 0]; ok = (x >= -1e-10).all(1)
        x = np.maximum(x[ok], 0); V = np.zeros((len(x), n)); np.put_along_axis(V, I[ok], x / x.sum(1, keepdims=True), 1); out.append(V)
    V = np.concatenate(out)
    return V, np.einsum('ij,jk,ik->i', V, G, V) - V @ lam


def near(G, w, k):
    return stationary(G, 2 * G @ w, k)[1].min() + w @ G @ w


def unbiased(G, w, k):
    """r(w) and the slope of the supporting plane, by adding blends until no blend of k groups lies below the plane."""
    C = np.vstack([np.eye(len(w)), stationary(G, 2 * G @ w, k)[0]])
    for _ in range(80):
        r = linprog(np.einsum('ij,jk,ik->i', C, G, C), A_eq=C.T, b_eq=w, bounds=(0, None), method='highs'); lam = r.eqlin.marginals
        V, f = stationary(G, lam, k); low = np.argsort(f)[:40]; low = low[f[low] < -1e-11]
        if not len(low): break
        C = np.vstack([C, V[low]])
    return r.fun - w @ G @ w, lam


t0 = time.time(); n = 0; least = np.inf; far = 0
while n < 400:
    k = int(rng.integers(1, 4)); N = int(rng.integers(k + 2, 9)); P = int(rng.integers(k + 2, 10))
    G = gram(rng.dirichlet(np.full(P, .3), N), rng.dirichlet(np.full(P, 2.))); G /= np.trace(G); w = rng.dirichlet(np.ones(N)); r, lam = unbiased(G, w, k)
    if r < 1e-6: continue
    V, f = stationary(G, lam, N); x = V[f.argmin()]; I = np.flatnonzero(x > 1e-9); n += 1
    assert len(I) > k; d = near(G[np.ix_(I, I)], x[I] / x[I].sum(), k); least = min(least, d / r); far += near(G, w, k) < r / 2; assert d > r * (1 - 1e-4)
print(f'{n} random families: distance from x over r(w) at least {least:.4f}; at w itself the distance is below r(w)/2 in {far}', flush=True)


def matched(M, w, k, th):
    F = np.cumsum(M, 1); Fw = w @ F; lam = (th + np.arange(k)) / k; q = np.minimum(np.searchsorted(Fw - 1e-13, lam), M.shape[1] - 1)
    a = (lam - np.r_[0, Fw][q]) / (Fw[q] - np.r_[0, Fw][q]); Fl = np.c_[np.zeros(len(w)), F]; S = (1 - a) * Fl[:, q] + a * F[:, q]
    return F, Fw, S, np.vstack([np.ones(len(w)), (S[:, 1:] - S[:, :1]).T]), np.r_[1, np.arange(1, k) / k]


def rule(M, w, ln, k, th):
    F, Fw, S, A, b = matched(M, w, k, th); c = (th + np.floor(k * Fw - th)) / k; d = c + 1 / k
    v = linprog((F - S[:, :1]) @ (ln * (c + d - 2 * Fw)), A_eq=A, b_eq=b, bounds=(0, None), method='highs-ds').x
    f = v @ F - v @ S[:, 0] + th / k; e = f - Fw; major = (Fw - c) ** 2 + (f - c) * (c + d - 2 * Fw)
    assert (v > 1e-9).sum() <= k and np.abs(e ** 2 - (major - (f - c) * (d - f))).max() < 1e-9 and ((f - c) * (d - f)).min() > -1e-8
    return 12 * k * k * (ln @ e ** 2 - (ln @ e) ** 2)


# Part 2
M = np.array([[100, 0, 0, 0, 0, 0, 0, 0], [6, 4, 22, 0, 0, 68, 0, 0], [0, 0, 0, 0, 0, 0, 0, 100], [0, 0, 0, 0, 100, 0, 0, 0], [0, 0, 50, 0, 0, 0, 50, 0]]) / 100
w = np.array([22, 6, 33, 4, 35]) / 100; ln = np.array([8, 5, 20, 4, 10, 18, 14, 21]) / 100
one = np.mean([rule(M, w, ln, 2, (i + .5) / 1000) for i in range(1000)]); m, K, h = 8, 17, 6
A = np.zeros((m * (5 + h), m * (8 + h))); fill = np.full(h, 1 / m / h / K)
for c in range(m):
    a, b = c * (5 + h), c * (8 + h); A[a:a + 5, b:b + 8] = M; A[a + 5:a + 5 + h, b + 8:b + 8 + h] = np.eye(h)
W = np.tile(np.r_[w * 2 / K, fill], m); Ln = np.tile(np.r_[ln * 2 / K, fill], m)
c = np.array([rule(A, W, Ln, K, (i + .5) / 200) for i in range(200)])
print(f'best vertex for the majorant: 5 groups, k=2, mean over shifts {one:.3f}; 8 copies, k=17, best of 200 shifts {c.min():.3f}, mean {c.mean():.3f}', flush=True)
assert one > 1.29 and c.min() > 1.18


# Part 3
def fixed_levels(M, w, ln, k, th):
    F, Fw, S, A, b = matched(M, w, k, th); I = subsets(len(w), k); B = np.swapaxes(A.T[I], 1, 2); ok = np.abs(np.linalg.det(B)) > 1e-11
    x = np.linalg.solve(B[ok], np.broadcast_to(b[:, None], (ok.sum(), k, 1)))[..., 0]; g = (x > -1e-9).all(1); V = np.zeros((g.sum(), len(w))); np.put_along_axis(V, I[ok][g], x[g], 1)
    e = V @ F - Fw; cost = e ** 2 @ ln - (e @ ln) ** 2; r = linprog(cost, A_eq=V.T, b_eq=w, bounds=(0, None), method='highs'); assert r.status == 0
    return 12 * k * k * r.fun, 12 * k * k * cost.min()


M = np.array([[100, 0, 0, 0, 0, 0, 0, 0], [0, 100, 0, 0, 0, 0, 0, 0], [0, 0, 0, 100, 0, 0, 0, 0], [100, 0, 0, 0, 0, 0, 0, 0], [0, 0, 50, 0, 0, 16, 34, 0]]) / 100
w = np.array([10, 32, 28, 23, 7]) / 100; ln = np.array([33, 28, 6, 2, 3, 2, 10, 16]) / 100
c = np.array([fixed_levels(M, w, ln, 2, (i + .5) / 1000) for i in range(1000)]); r = 48 * unbiased(gram(M, ln), w, 2)[0]
print(f'laws with mean w on matched blends: 5 groups, k=2, best shift {c[:, 0].min():.3f}, mean {c[:, 0].mean():.3f}; without matching {r:.3f}; best vertex at each shift, mean {c[:, 1].mean():.3f}', flush=True)
assert c[:, 0].min() > 1.14 and r < 1
print(f'no violation ({time.time() - t0:.0f} s)')
