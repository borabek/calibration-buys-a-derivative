"""Random model of the proposition on many directions with fixed laws zero: win |a_v|^2 - |b_v|^2, a_g and b_g normal in m directions with variances r/m and 1/m.
How much does the best pair (exact) lose against the best blend found (local search, a lower bound)? Loss as a share of the best win, median and 90% point of 40 draws."""
import sys
import numpy as np
sys.path.insert(0, 'study')
from blend_audit import ascend
def loss(n, m, r, rng):
    a = rng.normal(size=(n, m)) * np.sqrt(r / m); b = rng.normal(size=(n, m)) / np.sqrt(m); K = a @ a.T - b @ b.T; d = np.diag(K)
    q = d[:, None] + d[None] - 2 * K; u = K - d[None]                         # value on t e_i + (1-t) e_j: d_j + 2 t u_ij + t^2 q_ij
    with np.errstate(all='ignore'): t = np.where(q < 0, np.clip(-u / q, 0, 1), 0)
    f = d[None] + 2 * t * u + t * t * q; i, j = np.unravel_index(f.argmax(), f.shape); two = max(f.max(), d.max())
    w0 = np.zeros(n); w0[i] += t[i, j]; w0[j] += 1 - t[i, j]; top, sup = two, 2
    for w in [w0, np.full(n, 1 / n)] + [.9 * np.eye(n)[g] + .1 / n for g in np.argsort(-d)[:20]] + list(rng.dirichlet(np.ones(n), 10)):
        w = ascend(K, w, 3000); v = w @ K @ w
        if v > top + 1e-10: top, sup = v, int((w > 1e-4).sum())
    return (top - two) / top if top > 0 else np.nan, sup
if __name__ == '__main__':
    rng = np.random.default_rng(0)
    for m in (1, 2, 5, 20):
        for r in (.25, .5, .8):
            out = []
            for n in (50, 200, 800):
                x = np.array([loss(n, m, r, rng) for _ in range(40)]); out.append(f'n={n}: {np.nanmedian(x[:, 0]):.3f} ({np.nanquantile(x[:, 0], .9):.3f}), groups {np.median(x[:, 1]):.0f}, no positive win {np.isnan(x[:, 0]).sum()}')
            print(f'm={m:2d} r={r}: ' + ' | '.join(out), flush=True)
