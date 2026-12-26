"""Three and more unrelated orders: a search for families above the conjectured constant.  A search, not a proof.

Part 1: 6 to 9 groups with up to four values each.  The best blend of k groups is found over all supports, the worst
lengths of the gaps between the values by a linear program, and the order of the values, the masses and the weights by
hill climbing.  Part 2: groups with three values along the nested orders of Newman and Nikolov, for 27 and 81 groups.
A local search for good blends and a linear program give a number that holds for all lengths of the gaps.
Printed: 12 k^2 times the squared distance up to a constant.  The conjecture says at most 1.
"""
import time, itertools, numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
def subsets(n, k): return [np.array(list(itertools.combinations(range(n), s))) for s in range(1, k + 1)]
def best(A, w, l, subs, tops=6):          # min over v (support <= k), c of sum l (A(v-w)-c)^2, exact
    m = l @ A; B = A - m; M = (B * l[:, None]).T @ B; q = M @ w; out = []
    for T in subs:
        s = T.shape[1]; K = np.zeros((len(T), s + 1, s + 1)); K[:, :s, :s] = M[T[:, :, None], T[:, None, :]] + 1e-11 * np.eye(s); K[:, :s, s] = K[:, s, :s] = 1
        r = np.ones((len(T), s + 1)); r[:, :s] = q[T]; x = np.linalg.solve(K, r[..., None])[..., 0][:, :s]; ok = np.flatnonzero(x.min(1) >= -1e-9)
        if not len(ok): continue
        V = np.zeros((len(ok), A.shape[1])); np.put_along_axis(V, T[ok], x[ok], 1); D = V - w; e = np.einsum('ij,jk,ik->i', D, M, D); o = np.argsort(e)[:tops]; out += [(e[i], V[i]) for i in o]
    out.sort(key=lambda t: t[0]); return out[:tops]
def game(A, w, k, subs, l=None, it=25, goal=0):
    G = len(A); l = np.ones(G) / G if l is None else l; C = []; lo = 0; bl = l
    for t in range(it):
        b = best(A, w, l, subs)
        if b[0][0] > lo: lo, bl = b[0][0], l
        for _, v in b: E = A @ (v - w); C.append((E - l @ E) ** 2)
        R = np.array(C); r = linprog(np.r_[np.zeros(G), -1], A_ub=np.c_[-R * 12 * k * k, np.ones(len(R))], b_ub=np.zeros(len(R)), A_eq=[np.r_[np.ones(G), 0]], b_eq=[1], bounds=[(0, None)] * G + [(None, None)], method='highs')
        if r.x is None: break
        up = r.x[-1]
        if up - 12 * k * k * lo < 3e-3 or up < goal: break
        l = .5 * bl + .5 * np.maximum(r.x[:-1], 0); l /= l.sum()
    return 12 * k * k * lo, bl
def cdf(seq, mass, n):                    # seq: list of (group, atom)
    A = np.zeros((len(seq) + 1, n))
    for i, (g, j) in enumerate(seq): A[i + 1] = A[i]; A[i + 1, g] += mass[g, j]
    return A[1:]
def run(a):
    seed, n, k, J, T, mode = a; r = np.random.default_rng(seed); subs = subsets(n, k); t0 = time.time(); top = (0, None)
    while time.time() - t0 < T:
        mass = np.ones((n, J)) / J if r.random() < .5 else np.tile(r.dirichlet(np.ones(J) * 2), (n, 1)); w = np.ones(n) / n
        seq = [(int(g), j) for j in range(J) for g in r.permutation(n)]; val, l = game(cdf(seq, mass, n), w, k, subs, it=12); stale = 0
        while stale < 60 and time.time() - t0 < T:
            s, m, u = list(seq), mass, w; c = r.random()
            if c < .45: i, h = r.integers(len(s), size=2); s[i], s[h] = s[h], s[i]
            elif c < .7: x = s.pop(r.integers(len(s))); s.insert(r.integers(len(s) + 1), x)
            elif c < .85: u = w * np.exp(.3 * r.normal(size=n)); u /= u.sum()
            else: m = mass * np.exp(.2 * r.normal(size=(1, J) if mode else mass.shape)); m = m / m.sum(1, keepdims=True)
            x, y = game(cdf(s, m, n), u, k, subs, it=12, goal=val)
            if x > val + 1e-4: seq, mass, w, val, l, stale = s, m, u, x, y, 0
            else: stale += 1
        if val > top[0]: top = (val, (seq, mass.round(4).tolist(), w.round(4).tolist()))
    return n, k, J, top
def three(x):
    if len(x) == 1: return [x, x, x]
    m = len(x) // 3; P = [three(x[i * m:(i + 1) * m]) for i in range(3)]
    return [P[0][0] + P[1][0] + P[2][0], P[2][1] + P[0][1] + P[1][1], P[1][2] + P[2][2] + P[0][2]]
def fit(M, w, T):                        # best weights on T, nonnegative, sum one: drop negative ones until none is left
    T = list(T)
    while True:
        s = len(T); K = np.zeros((s + 1, s + 1)); K[:s, :s] = M[np.ix_(T, T)] + 1e-11 * np.eye(s); K[:s, s] = K[s, :s] = 1; x = np.linalg.solve(K, np.r_[M[T] @ w, 1])[:s]
        if x.min() >= -1e-10: break
        T.pop(int(x.argmin()))
    v = np.zeros(len(w)); v[T] = x; d = v - w; return d @ M @ d, v, T
def search(A, w, l, k, r, starts):
    B = A - l @ A; M = (B * l[:, None]).T @ B; n = len(w); out = []
    for T in starts:
        e, v, T = fit(M, w, T); bad = 0
        while bad < 150:
            U = [i for i in range(n) if i not in T]; Z = list(T)
            if len(Z) >= k: Z.pop(r.integers(len(Z)))
            Z.append(U[r.integers(len(U))]); f, u, Z = fit(M, w, Z)
            if f < e - 1e-12: e, v, T, bad = f, u, Z, 0
            else: bad += 1
        out.append((e, v, T))
    return sorted(out, key=lambda t: t[0])
def upper(a):                             # an upper bound that holds for all lengths of the gaps
    n, k, name, p, seed = a; r = np.random.default_rng(seed); J = 3; O = three(list(range(n))) if name == 'nested' else [list(map(int, r.permutation(n))) for _ in range(J)]
    A = cdf([(g, j) for j in range(J) for g in O[j]], np.tile(p, (n, 1)), n); w = np.ones(n) / n; G = len(A); l = np.ones(G) / G; C = []; T0 = [r.choice(n, k, replace=False) for _ in range(4)]; t0 = time.time(); up = 9; low = 0
    while time.time() - t0 < 18:
        b = search(A, w, l, k, r, T0); low = max(low, 12 * k * k * b[0][0]); T0 = [b[0][2]] + [r.choice(n, k, replace=False) for _ in range(2)]
        for _, v, _ in b: E = A @ (v - w); C.append((E - l @ E) ** 2)
        R = np.array(C) * 12 * k * k; q = linprog(np.r_[np.zeros(G), -1], A_ub=np.c_[-R, np.ones(len(R))], b_ub=np.zeros(len(R)), A_eq=[np.r_[np.ones(G), 0]], b_eq=[1], bounds=[(0, None)] * G + [(None, None)], method='highs')
        if q.x is None: break
        up = min(up, q.x[-1]); l = .6 * l + .4 * np.maximum(q.x[:-1], 0); l /= l.sum()
    return n, k, p, up
def go(x): return (x[0], upper(x[1])) if x[0] == 'nested' else (x[0], run(x[1]))
if __name__ == '__main__':
    e = np.ones(3) / 3; m = np.array([.6, .2, .2]); T = 18; ok = True
    jobs = [('exact', (i, n, k, J, T, i % 2)) for i, (n, k, J) in enumerate([(7, 3, 1), (7, 3, 3), (8, 4, 3), (9, 4, 1), (9, 4, 3), (9, 6, 3), (8, 5, 4)])]
    jobs += [('nested', (27, 9, 'nested', e, 1)), ('nested', (27, 14, 'nested', e, 1)), ('nested', (27, 14, 'nested', m, 1)), ('nested', (81, 27, 'nested', e, 1))]
    with Pool(4) as pool: R = pool.map(go, jobs, chunksize=1)
    for kind, x in R:
        if kind == 'exact': n, k, J, (v, _) = x; print(f'{n} groups, {J} values, k = {k}: largest value found {v:.3f}')
        else: n, k, p, v = x; print(f'{n} groups, nested orders, masses {np.round(p, 2)}, k = {k}: at most {v:.3f}')
        ok &= v <= 1
    assert ok; print('no family above the conjectured value 1')
