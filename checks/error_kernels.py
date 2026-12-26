"""Error term for kernels that are not powers, one dimension. Phi is odd, K(z) = z Phi(z), and Phi(z) = |z|^(q-1) sgn z + smoother terms.
Family of the lower bound with calibration error e, as in one_derivative_lower.py, with |t|^(1+gamma) and |t|^gamma sgn t replaced by K and Phi, q = 1 + gamma.
All supports of k out of 2k groups. The scores stay in a bounded interval and their local scale shrinks like 1/k. Predicted: loss of order k^-(1+q) for e = 0, and an extra term of order e k^-q."""
import sys
import numpy as np
sys.path.insert(0, 'checks')
import one_derivative_lower as od
KERNELS = {'|z|^1.5': (1.5, lambda t: np.abs(t) ** 1.5), '1 - exp(-|z|^1.5)': (1.5, lambda t: -np.expm1(-np.abs(t) ** 1.5)), '|z|^1.25 + z^2 exp(-z^2)/4': (1.25, lambda t: np.abs(t) ** 1.25 + t * t * np.exp(-t * t) / 4),
           '1 - exp(-|z|^1.75)': (1.75, lambda t: -np.expm1(-np.abs(t) ** 1.75))}
def family(K, q, k, e, c0):
    phi = lambda t: np.where(t == 0, 0, K(t) / np.where(t == 0, 1, t)); n = 2 * k; a = 1 / (16 * n); h = a / 8; x = 3 / 8 + a * np.arange(n); I = np.empty((n, n)); T = np.empty((n, n)); seen = {}
    def ev(d):
        key = round(abs(d) / a, 6)
        if key not in seen: seen[key] = (od.even_avg(K, abs(d), h), od.odd_avg(phi, abs(d), h))
        return seen[key]
    for i in range(n):
        for j in range(n): s, m = ev(x[i] - x[j]), ev(1 - x[i] - x[j]); I[i, j] = (s[0] + m[0]) / 2; T[i, j] = e * (s[1] + m[1]) / 2
    u = lambda s: K(s) / 4 + K(s - .5) / 2 + K(1 - s) / 4; g = lambda s: phi(s) / 4 + phi(s - .5) / 2 + phi(s - 1) / 4
    Iom = K(np.array(.5)) / 2 + K(np.array(1.)) / 8; one = np.array([od.one_avg(u, y, h)[0] for y in x]); A = e * np.array([(od.one_avg(g, y, h)[1] + od.one_avg(g, 1 - y, h)[1]) / 2 for y in x])
    lin = one - Iom + A; J = .5 * (I - one[:, None] - one[None] + Iom); Q = J + T - A[:, None]; M = -(Q + Q.T) / 2; c = c0 / k; grad = -lin + 2 * c * M.sum(1); return M, c * grad.sum() / grad, c
if __name__ == '__main__':
    ks = np.arange(2, 8)
    for name, (q, K) in KERNELS.items():
        R = {}
        for e in (0, 1 / 32):
            out = []
            for k in ks:
                M, w, c = family(K, q, k, e, .02); assert np.linalg.eigvalsh(M)[0] > 0 and 0 < w.min() and w.max() <= 1; out.append(4 * od.gap(M, w, c, k))
            R[e] = np.array(out)
        r = lambda v: ' '.join(f'{t:.2f}' for t in np.diff(np.log(v)) / np.diff(np.log(ks)))
        print(f'{name:<28} calibrated {r(R[0])} (law {-1 - q:.2f}) | error term {r(R[1 / 32] - R[0])} (law {-q:.2f})', flush=True)
