"""Error term for kernels without a power singularity, one dimension: one minus the Matern kernel of smoothness q/2, for q = 2 (a logarithm at 0) and q = 1.5, 2.5 beside it.
(1) The field G(z) = int_0^1 K(tz) dt/t has the symbol |x|^-1 int_|x|^inf kappa, which is positive. (2) Family of the lower bound, all supports of k out of 2k groups:
the calibrated loss has order k^-(1+q) and the error term order e k^-q."""
import sys
import numpy as np
from scipy.integrate import quad
from scipy.special import gamma, kv
sys.path.insert(0, 'checks')
import error_kernels as ek
import one_derivative_lower as od


def matern(q, c=4.0):
    n = q / 2
    def K(t):
        r = np.maximum(c * np.abs(np.asarray(t, float)), 1e-7)
        return np.where(np.asarray(t) == 0, 0, 1 - 2 ** (1 - n) / gamma(n) * r ** n * kv(n, r))
    return K


if __name__ == '__main__':
    K = matern(2, 1.0); worst = 0                                   # kappa(x) = (1 + x^2)^(-3/2) / 2, tail integral (1 - x / sqrt(1 + x^2)) / 2
    for z in (.1, .5, 1.):
        G = quad(lambda t: float(K(t * z)) / t, 1e-9, 1, limit=200)[0]
        sym = lambda x: (1 - x / np.sqrt(1 + x * x)) / (2 * x)
        H = 2 * (quad(lambda x: (1 - np.cos(x * z)) * sym(x), 1e-12, 200, limit=2000)[0] + quad(sym, 200, np.inf)[0])
        worst = max(worst, abs(G - H) / G)
    print(f'symbol of the field: largest relative error {worst:.1e}'); assert worst < 1e-2
    ks = np.arange(2, 8)
    for q in (1.5, 2.0, 2.5):
        R = {}
        for e in (0, 1 / 32):
            out = []
            for k in ks:
                M, w, c = ek.family(matern(q), q, k, e, .02); assert np.linalg.eigvalsh(M)[0] > 0 and 0 < w.min() and w.max() <= 1; out.append(4 * od.gap(M, w, c, k))
            R[e] = np.array(out)
        r = lambda v: ' '.join(f'{t:.2f}' for t in np.diff(np.log(v)) / np.diff(np.log(ks)))
        print(f'Matern, q = {q}: calibrated {r(R[0])} (law {-1 - q:.2f}) | error term {r(R[1 / 32] - R[0])} (law {-q:.2f})', flush=True)
