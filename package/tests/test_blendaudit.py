"""python package/tests/test_blendaudit.py [seconds]. Random files against an exact maximum over all faces of the box, which shares no code with the package, and against direct counting of pairs."""
import itertools, sys, time
import numpy as np
from blendaudit import compare


def faces(M, lo, hi):
    """largest v'Mv between the limits with sum 1, exact: in every face the stationary point"""
    K = len(lo); best = -np.inf
    for kind in itertools.product((0, 1, 2), repeat=K):                          # at the lower limit, at the upper limit, free
        kind = np.array(kind); f = np.flatnonzero(kind == 2); k = len(f); v = np.where(kind == 1, hi, lo).astype(float)
        if k == 0: continue
        v[f] = 0; m = 1 - v.sum()
        if k == 1: v[f] = m
        else:
            A = np.zeros((k + 1, k + 1)); A[:k, :k] = 2 * M[np.ix_(f, f)]; A[:k, k] = A[k, :k] = 1
            try: v[f] = np.linalg.solve(A, np.r_[-2 * M[f] @ v, m])[:k]
            except np.linalg.LinAlgError: continue
        if (v >= lo - 1e-11).all() and (v <= hi + 1e-11).all() and abs(v.sum() - 1) < 1e-9: best = max(best, v @ M @ v)
    return best


def count(y, g, s, v):
    n = np.bincount(g); c = v[g] / n[g]; i, j = np.flatnonzero(y == 1), np.flatnonzero(y == 0); d = s[i][:, None] - s[j][None]; W = np.outer(c[i], c[j]); return (W * ((d > 0) + .5 * (d == 0))).sum() / W.sum()


def matrix(y, g, s, K):
    """the matrix of a score from direct counts for every pair of groups"""
    n = np.bincount(g); X = np.zeros((K, K))
    for a in range(K):
        for b in range(K): d = s[(g == a) & (y == 1)][:, None] - s[(g == b) & (y == 0)][None]; X[a, b] = ((d > 0) + .5 * (d == 0)).sum() / n[a] / n[b]
    return X


def problem(r, K):
    g = np.repeat(np.arange(K), r.integers(12, 40, K)); y = (r.random(len(g)) < (r.random(K) * .6 + .2)[g]).astype(int)
    for h in range(K): y[np.flatnonzero(g == h)[:2]] = [0, 1]
    return g, y, [np.round(r.normal(size=len(g)) + y * r.random() + r.normal(size=K)[g] * .7, 1) for _ in range(2)]


def run(limit=55, most=1000):
    t0 = time.time(); r = np.random.default_rng(7); T = 0; gap = [0., 0.]; hidden = 0
    while T < most and time.time() - t0 < limit:
        K = int(r.choice([2, 3, 4, 5], p=[.2, .4, .3, .1])); g, y, (a, b) = problem(r, K); f = float(r.choice([1.1, 1.5, 3])); R = compare(y, g, dict(a=a, b=b), f); w = np.bincount(g) / len(g); p = np.bincount(g, y) / np.bincount(g); XA, XB = matrix(y, g, a, K), matrix(y, g, b, K)
        for e in R['runs']:
            sign = 1 if e['A'] == 'a' else -1; D = sign * (XB - XA); U = (D + D.T) / 2; P = np.outer(p, 1 - p); P = (P + P.T) / 2
            for name, lo, hi in (('near', w / f, np.minimum(w * f, 1)), ('all', np.zeros(K), np.ones(K))):
                v, x, u = np.asarray(e[name + '_blend']), e[name], e[name + '_bound']; assert abs(v.sum() - 1) < 1e-9 and (v >= lo - 1e-9).all() and (v <= hi + 1e-9).all(), 'the blend breaks a limit'
                assert abs(sign * (count(y, g, b, v) - count(y, g, a, v)) - x) < 1e-9, 'the win is not the one on the blend'
                assert faces(U - (x + 1e-7) * P, lo, hi) <= 1e-12, 'a better blend exists'; assert u >= x - 1e-12; gap[name == 'all'] = max(gap[name == 'all'], u - x)
            hidden += e['groups_won'] == 0 and e['all'] > 1e-6
        T += 1
    return T, gap, hidden


def test_random_files(): T, gap, _ = run(30, 300); assert T >= 100 and gap[1] < 2e-3


def test_errors():
    for y, g, s, word in (([0, 1, 0], 'aab', [1., 2., 3.], 'without the outcome'), ([0, 1, 2, 1], 'aabb', [1., 2., 3., 4.], '0 or 1'), ([0, 1, 0, 1], 'aabb', [1., 2., np.nan, 4.], 'not a number')):
        try: compare(y, list(g), dict(a=np.array(s), b=np.array(s))); raise AssertionError('no error')
        except ValueError as e: assert word in str(e)


if __name__ == '__main__':
    t0 = time.time(); test_errors(); T, gap, hidden = run(float(sys.argv[1]) if len(sys.argv) > 1 else 55); assert T >= 100
    print(f'{T} random files, both directions, small shifts and all blends: every win equal to the direct count, no better blend in any face; largest distance of the bound {gap[0]:.5f} (small shifts), {gap[1]:.5f} (all blends); {hidden} wins on a blend without a win in any group; {time.time() - t0:.0f} s')
