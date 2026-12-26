"""Tests a certificate of tool/audit.py against the file with the people. Only the standard library, whole numbers and fractions.

  python tool/check.py people.csv certificate.json

Let c_ij = positives of i times negatives of j, and w_ij = the sum over these pairs of (2 if B ranks the pair correctly, 1 if tied, 0 if not) minus the same for A.
On the blend with weights v_i n_i, B beats A by v'Wv / (2 v'Cv). So the bound t holds on every blend if 2t(C + C') - (W + W') = L / D + (positive definite) with L >= 0."""
import csv, json, sys
from fractions import Fraction as F
from itertools import groupby
def ranked(rows, s, K):
    T = [[0] * K for _ in range(K)]; below = [0] * K
    for _, tie in groupby(sorted(rows, key=lambda r: r[s]), key=lambda r: r[s]):
        tie = list(tie); here = [0] * K; up = [0] * K
        for r in tie:
            if r[1]: up[r[0]] += 1
            else: here[r[0]] += 1
        for i in range(K):
            if up[i]:
                for j in range(K): T[i][j] += up[i] * (2 * below[j] + here[j])
        for j in range(K): below[j] += here[j]
    return T
def check(path, cert):
    c = json.load(open(cert)); q = c['columns']; names = c['groups']; K = len(names); at = {m: i for i, m in enumerate(names)}
    if len(at) != K: return 'a group is listed twice'
    with open(path, newline='') as f: rows = [(at.get(r[q['group']], -1), float(r[q['outcome']]), float(r[q['a']]), float(r[q['b']])) for r in csv.DictReader(f)]
    if any(r[0] < 0 for r in rows): return 'the file has a group that the certificate does not know'
    if any(r[1] not in (0, 1) or r[2] != r[2] or r[3] != r[3] for r in rows): return 'an outcome is not 0 or 1, or a score is not a number'
    pos, neg = [0] * K, [0] * K
    for r in rows: (pos if r[1] else neg)[r[0]] += 1
    if 0 in pos or 0 in neg: return 'a group has only one outcome'
    A, B = ranked(rows, 2, K), ranked(rows, 3, K); W = [[B[i][j] - A[i][j] for j in range(K)] for i in range(K)]; C = [[pos[i] * neg[j] for j in range(K)] for i in range(K)]
    v = [F(c['blend'].get(m, '0')) / (pos[i] + neg[i]) for i, m in enumerate(names)]
    if set(c['blend']) - set(at) or min(v) < 0 or not any(v): return 'the blend is not valid'
    form = lambda M: sum(v[i] * v[j] * M[i][j] for i in range(K) for j in range(K) if v[i] and v[j]); win = form(W) / (2 * form(C))
    if win != F(c['win']): return 'the win on the blend is not the stated one'
    t = F(c['bound']); d, low = c['denominator'], c['multipliers']
    if type(d) is not int or d <= 0 or len(low) != K or any(len(r) != i + 1 or any(type(x) is not int or x < 0 for x in r) for i, r in enumerate(low)): return 'the multipliers are not valid'
    a, b = t.numerator, t.denominator; M = [[d * (2 * a * (C[i][j] + C[j][i]) - b * (W[i][j] + W[j][i])) - b * low[max(i, j)][min(i, j)] for j in range(K)] for i in range(K)]; last = 1
    for r in range(K):                                                 # all leading minors, without fractions
        if M[r][r] <= 0: return 'the bound is not proved'
        for i in range(r + 1, K):
            for j in range(r + 1, K): M[i][j] = (M[i][j] * M[r][r] - M[i][r] * M[r][j]) // last if j >= i else M[j][i]
        last = M[r][r]
    return len(rows), K, win, t
if __name__ == '__main__':
    if len(sys.argv) != 3: sys.exit(__doc__)
    r = check(*sys.argv[1:])
    if isinstance(r, str): sys.exit('REJECTED: ' + r)
    print(f'ACCEPTED for {r[0]} people in {r[1]} groups\n  on the stated blend B beats A by exactly {r[2]} = {float(r[2]):+.7f}\n  on every blend B beats A by at most {r[3]} = {float(r[3]):+.7f}')
