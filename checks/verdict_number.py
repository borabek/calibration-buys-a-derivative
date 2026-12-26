"""How many groups show the VERDICT alone, for uncalibrated scores with LA and LB values?
Claim: LA + LB - 2 if LA and LB have the same parity, LA + LB - 1 otherwise. For every pair up to 5 values we build that many
groups at threshold 0: B never reaches A on a blend of fewer groups, and ties with A on one blend of all. A small shift then lets B win."""
import sys, itertools
import numpy as np
from scipy.linalg import null_space
ARGS = sys.argv[1:]; sys.argv = sys.argv[:1]
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()): from coarse_exact import forms, best
rng = np.random.default_rng(3); ok = 0; out = []
def pt(LA, LB):
    x = []; p = rng.uniform(.35, .65)
    for L in (LB, LA): b, c = rng.dirichlet(4 * np.ones(L)), rng.dirichlet(4 * np.ones(L)); x += [p * b, p * b + (1 - p) * c]
    return np.concatenate(x)
for LA, LB in [(a, b) for a in range(1, 6) for b in range(1, 6) if a + b > 2]:
    r = LA + LB - (2 if (LA - LB) % 2 == 0 else 1); U, P, B, W = forms(LA, LB, False); f = lambda x: x @ U @ x; x, z = pt(LA, LB), pt(LA, LB)
    while f(x) >= 0: x = pt(LA, LB)
    while f(z) <= 0: z = pt(LA, LB)
    lo, hi = 0., 1.
    for _ in range(200): m = (lo + hi) / 2; lo, hi = (m, hi) if f(x + m * (z - x)) < 0 else (lo, m)
    x = x + lo * (z - x); E = np.linalg.eigvalsh(B.T @ U @ B); assert (E < -1e-9).sum() == r, (LA, LB, r, E)
    y = B @ (B.T @ (U @ x)); H = B @ null_space(np.array([(U @ x) @ B, (U @ y) @ B])); e, V = np.linalg.eigh(H.T @ U @ H); N = H @ (V[:, e < -1e-9] / np.sqrt(-e[e < -1e-9])); assert N.shape[1] == r - 1
    u, s, _ = np.linalg.svd(np.eye(r) - 1 / r); D = (u[:, :r-1] * s[:r-1]) @ N.T; eta = .5 * x.min() / max(abs(D).max(), 1e-9)
    while any((q[o:o+L] >= q[o+L:o+2*L]).any() or q.min() <= 0 for q in x + eta * D for o, L in ((0, LB), (2 * LB, LA))): eta /= 2
    X = x + eta * D; X /= (X @ W)[:, None]; few = best(U, P, X, r - 1) if r > 1 else -1.; full = best(U, P, X, r); tie = abs(f(x)) / P(x) if callable(P) else abs(f(x)) / (x @ P @ x)
    S = X.copy(); S2 = None                                      # shift a little so that B wins on the blend of all groups only
    q = (LB, 0, 1) if LB > 1 else (LA, 2 * LB, -1); L, o, sg = q; d = np.zeros(X.shape[1]); d[o + L - 1] += sg; d[o] -= sg; h = 1.
    for _ in range(60):
        S = X + h * eta * d; good = (S > 0).all() and all((S[:, a:a+M] < S[:, a+M:a+2*M]).all() for a, M in ((0, LB), (2 * LB, LA)))
        if good and best(U, P, S, r) > 0 and (r == 1 or best(U, P, S, r - 1) < 0): S2 = S; break
        h /= 2
    if '-v' in ARGS: print(LA, LB, 'r', r, 'tie %.0e few %.2e full %.2e eta %.1e shift' % (tie, few, full, eta), S2 is not None)
    ok += few < 0 and tie < 1e-12 and full < 1e-12 and S2 is not None; out.append(f'{LA},{LB}:{r}')
print('LA,LB:verdict number', ' '.join(out)); print(f'{ok} of {len(out)} constructions: B loses on every blend of fewer groups and wins on a blend of all')
