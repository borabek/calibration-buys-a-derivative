"""The audit of small shifts in study/fields.py against a second method, and planted errors.
Part 1: 1000 random problems with 3 to 7 groups. `near` must agree with the exact maximum over all faces of the box, and its upper bound must lie above it.
Part 2: the AUROC of a blend against a direct count over all pairs of people.          Part 3: the upper bound alone, on forms that have nothing to do with a maximum found before.          Part 4: five planted errors, each must be noticed."""
import sys, time
import numpy as np
sys.path[:0] = ['study', 'checks']
import fields
from blend_audit import cross_matrix, pencil
from bounded_shifts import top
def problem(rng, K):
    n = rng.integers(20, 60, K); g = np.repeat(np.arange(K), n); q = rng.random(K) * .6 + .2; y = (rng.random(len(g)) < q[g]).astype(int); s = [np.round(rng.normal(size=len(g)) + y * rng.random() + rng.normal(size=K)[g] * .7, 1) for _ in range(2)]
    for h in range(K): y[np.flatnonzero(g == h)[:2]] = [0, 1]
    return g, y, s, rng.dirichlet(np.ones(K) * 4)
def matrices(g, y, s, K, X=cross_matrix): return [X(np.unique(a, return_inverse=True)[1], y, g, K) for a in s], np.bincount(g, y, K) / np.bincount(g, minlength=K)
def exact(U, P, w, f):
    """largest value on the box, by bisection on the exact maximum of a quadratic form over all faces"""
    lo, hi = w / f, np.minimum(w * f, 1); a, b = -1., 1.
    for _ in range(34):
        t = (a + b) / 2
        if top(U - t * P, lo, hi, len(w))[-1] > 0: a = t
        else: b = t
    return (a + b) / 2
def direct(g, y, s, v, K):
    n = np.bincount(g, minlength=K); c = v[g] / n[g]; i, j = np.flatnonzero(y == 1), np.flatnonzero(y == 0); d = s[i][:, None] - s[j][None]; W = np.outer(c[i], c[j]); return (W * ((d > 0) + .5 * (d == 0))).sum() / W.sum()
def verdict(near, T, X=cross_matrix, seed=0, stop=False):
    rng = np.random.default_rng(seed); bad = 0; gap = 0
    for _ in range(T):
        K = int(rng.integers(3, 8 if T > 100 else 6)); g, y, s, w = problem(rng, K); (A, B), p = matrices(g, y, s, K, X); U, P = pencil(A, B, p); b, v, ub = near(U, P, w); lo, hi = w / 1.5, np.minimum(w * 1.5, 1); e = [p @ fields.fill(c, lo, hi) for c in (p, -p)]; up = b + max(ub, 0) / min(x * (1 - x) for x in e)
        t = direct(g, y, s[1], v, K) - direct(g, y, s[0], v, K) if (v >= lo - 1e-9).all() and (v <= hi + 1e-9).all() else np.inf; x = exact(U, P, w, 1.5) if K < 7 or rng.random() < .1 else b
        if abs(t - b) > 1e-9 or abs(x - b) > 1e-7 or up < x - 1e-9: bad += 1
        gap = max(gap, up - b)
        if stop and bad: break
    return bad, gap
def bounds(T, share=1., seed=0):
    """how often the upper bound lies below the exact maximum of a random form on a random box"""
    rng = np.random.default_rng(seed); low = 0
    for _ in range(T):
        K = int(rng.integers(3, 7)); w = rng.dirichlet(np.ones(K) * 4); lo, hi = w / 1.5, np.minimum(w * 1.5, 1); A = rng.normal(size=(K, K)); M = A + A.T; low += fields.ceiling(M, w, lo, hi, share) < top(M, lo, hi, K)[-1] - 1e-10
    return low
if __name__ == '__main__':
    t0 = time.time(); good = fields.near; bad, gap = verdict(good, 1000); print(f'1000 random problems: {bad} disagree with the exact maximum or with the direct count; largest gap of the upper bound {gap:.5f}, {time.time() - t0:.0f} s', flush=True); assert bad == 0
    n = bounds(2000); print(f'2000 random forms: the upper bound lies below the exact maximum in {n}', flush=True); assert n == 0; n = bounds(300, .5); print(f'planted error, multipliers of the bound halved: ' + ('noticed' if n else 'NOT NOTICED'), flush=True); assert n
    def ties(c, y, g, K): return cross_matrix(c, 1 - y, g, K).T                                                    # positives and negatives exchanged
    def noties(c, y, g, K): return cross_matrix(2 * c + (y == 1), y, g, K)                                         # ties counted as won
    def lazy(U, P, w): return float(w @ U @ w / (w @ P @ w)), w, good(U, P, w)[2]                                  # no search
    def wide(U, P, w): return good(U, P, w, f=2.)                                                                  # wrong factor
    for n, f, X in (('positives and negatives exchanged', good, ties), ('ties counted as won', good, noties), ('no search', lazy, cross_matrix), ('wrong factor', wide, cross_matrix)):
        b, _ = verdict(f, 40, X, 1, True); print(f"planted error, {n}: {'noticed' if b else 'NOT NOTICED'}", flush=True); assert b
