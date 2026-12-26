"""Audit of two risk scores over every blend of the given groups.

  python tool/audit.py people.csv --group region --outcome sick --a score_a --b score_b --out certificate.json

The file has one row per person. The outcome is 0 or 1, and a higher score means a higher risk. A blend mixes the groups with any weights.
The question: on which blend does B beat A in AUROC, and by how much at most? The answer has two sides, a blend that reaches a win
and an upper bound for all blends. Both are statements about the rows in the file, not about a larger population.
The certificate is tested by tool/check.py, which shares no code with this file and calculates in whole numbers only."""
import argparse, csv, json, os, sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'study'))
from blend_audit import improve, pairs, search, triples
D = 2 ** 20                                                            # denominator of the multipliers

def read(path, group, outcome, a, b):
    with open(path, newline='') as f:
        rows = csv.DictReader(f); missing = [c for c in (group, outcome, a, b) if c not in (rows.fieldnames or [])]
        if missing: sys.exit(f'column not found: {", ".join(missing)}')
        G, Y, A, B = [], [], [], []
        for i, r in enumerate(rows, 2):
            try: y, u, v = float(r[outcome]), float(r[a]), float(r[b])
            except (TypeError, ValueError): sys.exit(f'line {i}: the outcome and both scores must be numbers')
            if y not in (0, 1) or not np.isfinite(u + v) or not r[group]: sys.exit(f'line {i}: the outcome must be 0 or 1, the scores finite and the group not empty')
            G.append(r[group]); Y.append(int(y)); A.append(u); B.append(v)
    if not G: sys.exit('the file has no rows')
    names = sorted(set(G)); at = {n: i for i, n in enumerate(names)}
    return names, np.array([at[x] for x in G]), np.array(Y), np.array(A), np.array(B)

def table(s, g, y, K):
    """T[i, j] = sum over positives of group i of 2 (negatives of j below) + (negatives of j tied), whole numbers"""
    level = np.unique(s, return_inverse=True)[1]; T = np.zeros((K, K), dtype=np.int64); pos = y == 1
    for j in range(K):
        c = np.bincount(level[(g == j) & ~pos], minlength=level.max() + 1); t = np.zeros(K, dtype=np.int64); np.add.at(t, g[pos], (2 * np.cumsum(c) - c)[level[pos]]); T[:, j] = t
    return T

def multipliers(M, iters=4000):
    """N >= 0, s and e with M + N <= s 11' + e I as quadratic forms, by the alternating direction method"""
    K = len(M); c = np.abs(M).max() or 1.; A = M / c; E = np.ones((K, K)); X = E / K ** 2; N = np.zeros((K, K)); S = N.copy(); sig = 1.; best = (np.inf,)
    for it in range(1, iters + 1):
        s = ((A + S + N).sum() + (X.sum() - 1) / sig) / K ** 2; l, V = np.linalg.eigh(s * E - A - N - X / sig); S = (V * np.maximum(l, 0)) @ V.T
        new = np.maximum(s * E - A - S - X / sig, 0); dual = np.abs(new - N).max() * sig; N = (new + new.T) / 2; R = A + S + N - s * E; X = X + sig * R
        if it % 50 == 0:
            e = max(np.linalg.eigvalsh(A + N - s * E)[-1], 0); best = min(best, (max(s, 0) + e, it, N, s, e), key=lambda r: r[0]); p = np.abs(R).max()
            if best[0] < 1e-9: break
            sig *= 1.5 if p > 3 * dual else (1 / 1.5 if dual > 3 * p else 1)
    return best[2] * c, best[3] * c, best[4] * c, X

def positive(A):
    """are all leading minors of a symmetric whole-number matrix positive (elimination without fractions)"""
    A = [list(r) for r in A]; K = len(A); last = 1
    for r in range(K):
        if A[r][r] <= 0: return False
        for i in range(r + 1, K):
            for j in range(i, K): A[i][j] = A[j][i] = (A[i][j] * A[r][r] - A[i][r] * A[r][j]) // last
        last = A[r][r]
    return True

def certificate(C, W, n, t0):
    """whole numbers L and a bound t = T / 10^7 with 2t(C + C') - (W + W') - L / D positive definite and L >= 0; t is t0 plus what the solver needs"""
    K = len(n); nn = np.outer(n, n); P = (C + C.T) / 2 / nn; U = (W + W.T) / 4 / nn; N, s, e, X = multipliers(U - t0 * P); s = max(s, 0)
    for mu in (1e-10, 1e-9, 1e-8, 1e-7, 1e-6):
        need = s + (e + mu) * np.eye(K); T = int(np.ceil((t0 + (need / P).max()) * 1e7)) + 1; t = T / 1e7
        L = np.floor(np.maximum(N + (t - t0) * P - need, 0) * 4 * nn * D); L = [[int(L[min(i, j), max(i, j)]) for j in range(K)] for i in range(K)]
        Q = [[D * (2 * T * int(C[i, j] + C[j, i]) - 10 ** 7 * int(W[i, j] + W[j, i])) - 10 ** 7 * L[i][j] for j in range(K)] for i in range(K)]
        if positive(Q): return T, L, X
    return None

def audit(g, y, a, b, K, rounds=4):
    pos, neg = np.bincount(g, y, K).astype(np.int64), np.bincount(g, 1 - y, K).astype(np.int64); n = pos + neg; C = np.outer(pos, neg); TA, TB = table(a, g, y, K), table(b, g, y, K); W = TB - TA
    P = (C + C.T) / 2 / np.outer(n, n); U = (W + W.T) / 4 / np.outer(n, n); one = np.diag(U) / np.diag(P); two = pairs(U, P); three = triples(U, P, None) if 3 <= K <= 120 else two
    best = max(search(U, P), two, three, (one.max(), np.eye(K)[one.argmax()]), key=lambda r: r[0]); cert = None; t0 = best[0]
    for _ in range(rounds):
        c = certificate(C, W, n, t0)
        if c is None: break
        x = np.maximum(c[2].sum(0), 0)
        if x.sum() > 0: best = max(best, improve(U, P, x / x.sum()), key=lambda r: r[0])
        if cert is None or c[0] < cert[0]: cert = c
        if cert[0] / 1e7 - best[0] < 1e-6: break
        t0 = best[0] + (cert[0] / 1e7 - best[0]) * .5
    w = np.where(best[1] < 1e-9, 0, best[1]); w = [Fraction(round(x * 10 ** 6), 10 ** 6) for x in w / w.sum()]; v = [x / int(m) for x, m in zip(w, n)]
    form = lambda M: sum(v[i] * v[j] * int(M[i, j]) for i in range(K) for j in range(K) if v[i] and v[j])
    return dict(n=n, pos=pos, one=one, two=two[0], three=three[0], w=w, win=form(W) / (2 * form(C)), cert=cert, pooled=[M.sum() / (2 * C.sum()) for M in (TA, TB)])

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument('file'); p.add_argument('--out', default='certificate.json')
    for c in ('group', 'outcome', 'a', 'b'): p.add_argument('--' + c, required=True)
    o = p.parse_args(); names, g, y, a, b = read(o.file, o.group, o.outcome, o.a, o.b); K = len(names); pos = np.bincount(g, y, K); bad = [names[i] for i in range(K) if pos[i] in (0, (g == i).sum())]
    if bad: sys.exit('every group needs people with and without the outcome. Merge or leave out: ' + ', '.join(bad))
    r = audit(g, y, a, b, K); f = lambda x: f'{float(x):+.6f}'; used = [(names[i], w) for i, w in enumerate(r['w']) if w]
    print(f"{len(y)} people, {K} groups, outcome rate {y.mean():.4f}\nAUROC on the file as it is: A {r['pooled'][0]:.6f}, B {r['pooled'][1]:.6f}")
    print(f"largest margin of B over A\n  in a single group     {f(r['one'].max())}  ({names[int(r['one'].argmax())]})")
    if K > 1: print(f"  on blends of two      {f(r['two'])}")
    if 3 <= K <= 120: print(f"  on blends of three    {f(r['three'])}  (search)")
    print(f"  on any blend, found   {f(r['win'])}  " + ', '.join(f'{m} {float(w):.4f}' for m, w in sorted(used, key=lambda x: -x[1])))
    if r['cert'] is None: sys.exit('  on any blend, proved  no certificate was found')
    T, L, _ = r['cert']; print(f"  on any blend, at most {f(T / 1e7)}  (certificate)")
    print('verdict: ' + ('A loses on no blend of these groups.' if T <= 0 else f"A is beaten on some blend{', although it is not beaten in any single group' if r['one'].max() <= 0 else ''}." if r['win'] > 0 else f'no win of B was found, and none is larger than {T / 1e7:.7f}.'))
    json.dump(dict(columns=dict(group=o.group, outcome=o.outcome, a=o.a, b=o.b), groups=names, bound=f'{T}/10000000', denominator=D, multipliers=[L[i][:i + 1] for i in range(K)], blend={m: str(w) for m, w in used}, win=str(r['win'])), open(o.out, 'w'))
    print(f'wrote {o.out}, test it with: python tool/check.py {o.file} {o.out}')
