"""tool/audit.py and tool/check.py. 40 random files with ties: the stated win against direct counting of pairs with weights, the best win against a search from many random starts,
the certificate accepted by the independent checker, and 400 damaged certificates or files rejected. Then one file with 51 groups, and one in which A loses nowhere."""
import copy, csv, json, os, sys, tempfile, time
from fractions import Fraction as F
import numpy as np
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tool'); sys.path.insert(0, ROOT)
import audit, check
rng = np.random.default_rng(0)
def write(path, g, y, a, b):
    with open(path, 'w', newline='') as f: w = csv.writer(f); w.writerow(['g', 'y', 'a', 'b']); w.writerows(zip([f'g{i:02d}' for i in g], y, a, b))
def solve(path, out):
    names, g, y, a, b = audit.read(path, 'g', 'y', 'a', 'b'); K = len(names); r = audit.audit(g, y, a, b, K); T, L, _ = r['cert']
    json.dump(dict(columns=dict(group='g', outcome='y', a='a', b='b'), groups=names, bound=f'{T}/10000000', denominator=audit.D, multipliers=[L[i][:i + 1] for i in range(K)], blend={m: str(w) for m, w in zip(names, r['w']) if w}, win=str(r['win'])), open(out, 'w')); return r, g, y, a, b
def data(K, n, shift, noise=1., grid=1):
    g = np.repeat(np.arange(K), n); y = (rng.random(K * n) < np.repeat(rng.uniform(.15, .7, K), n)).astype(int); y[::n] = 1; y[1::n] = 0; s = rng.normal(0, shift, (2, K)); return g, y, *(np.round((1.1 * y + s[m][g] + noise * rng.normal(size=K * n)) * grid) / grid for m in (0, 1))
with tempfile.TemporaryDirectory() as d:
    p, c, q, e = (os.path.join(d, x) for x in ('p.csv', 'c.json', 'q.csv', 'e.json')); gaps, rejected, hidden = [], 0, 0
    for trial in range(40):
        K = int(rng.integers(2, 13)); write(p, *data(K, 60, .8)); r, g, y, a, b = solve(p, c); out = check.check(p, c); assert not isinstance(out, str), out
        v = np.array([float(w) for w in r['w']]) / r['n']; v = v[g]; P, N = y == 1, y == 0; ww = np.outer(v[P], v[N]); direct = sum(z * (ww * ((s[P][:, None] > s[N][None]) + .5 * (s[P][:, None] == s[N][None]))).sum() for z, s in ((-1, a), (1, b))) / ww.sum(); assert abs(direct - float(r['win'])) < 1e-12
        C = np.outer(r['pos'], r['n'] - r['pos']); W = audit.table(b, g, y, K) - audit.table(a, g, y, K); nn = np.outer(r['n'], r['n']); U, Q = (W + W.T) / 4 / nn, (C + C.T) / 2 / nn
        top = max(audit.improve(U, Q, w)[0] for w in rng.dirichlet(np.full(K, .4), 30)); t = float(out[3]); assert top <= t and top <= float(r['win']) + 2e-6; gaps.append(t - float(r['win'])); hidden += r['one'].max() < float(r['win']) - 1e-4
        good = json.load(open(c)); rows = open(p).read().split('\n')
        for k in range(10):
            x = copy.deepcopy(good); L = x['multipliers']; i = int(rng.integers(K)); j = int(rng.integers(i + 1)); lines = list(rows)
            if k == 0: x['bound'] = str(F(x['bound']) - F(1, 10 ** 5) - F(gaps[-1]).limit_denominator(10 ** 9))
            elif k == 1: L[i][j] = -1 - L[i][j]
            elif k == 2: L[i][i] += 10 ** 7 * x['denominator'] * 10 ** 4
            elif k == 3: x['win'] = str(F(x['win']) + F(1, 10 ** 12))
            elif k == 4: x['groups'][0] = 'other'
            elif k == 5: L.pop()
            elif k == 6: x['blend'][x['groups'][0]] = '-1/2'
            elif k == 7: x['columns']['a'], x['columns']['b'] = 'b', 'a'
            elif k == 8: x['multipliers'][i][j] = float(L[i][j]) + .5
            else: m = next(m for m in range(1, len(rows)) if rows[m].split(',')[0] in x['blend']); u = lines[m].split(','); u[1] = '01'[u[1] == '0']; lines[m] = ','.join(u)
            open(q, 'w').write('\n'.join(lines)); json.dump(x, open(e, 'w')); assert isinstance(check.check(q, e), str), (trial, k); rejected += 1
    print(f'40 random files, 2 to 12 groups: all certificates accepted, bound minus best win at most {max(gaps):.1e}, {hidden} files with a better blend than every single group; {rejected} damaged ones rejected')
    t = time.time(); write(p, *data(51, 400, .5)); r = solve(p, c)[0]; m = time.time(); out = check.check(p, c); assert not isinstance(out, str), out; print(f'51 groups, {51 * 400} people: win {float(out[2]):.6f}, bound {float(out[3]):.6f}, audit {m - t:.0f} s, check {time.time() - m:.0f} s')
    g, y, a, b = data(6, 300, .3); b = np.random.default_rng(1).normal(size=len(y)) + .3 * y; write(p, g, y, a, b); r = solve(p, c)[0]; out = check.check(p, c); assert not isinstance(out, str) and out[3] < 0, out; print(f'a file in which B wins on no blend: every margin is below {float(out[3]):.4f}, proved')
