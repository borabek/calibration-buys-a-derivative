"""The constant 1/12 for families with one inner atom per group. Groups x in (0,1) have density w and B has mass q(x) <= 1/(2 M) at x, M = max(x, 1-x), the rest on {0,1}, mean 1/2.
The blend puts the weight w/(m phi) on the m groups with Phi(x) = (theta + j)/m, where Phi' = phi is proportional to (w q)^(2/3).
Checked for four densities: some theta makes the total weight exactly 1; at this theta, and at every other one, m^2 times the squared error of B's curve tends to
(int (w q)^(2/3))^3 / 12, without any average over theta; the limit is at most 1/24, with equality for w = 1/(2 M^2) and the largest q."""
import numpy as np
from scipy.optimize import brentq
n = 1000000; x = (np.arange(n) + .5) / n; M = np.maximum(x, 1 - x); qmax = 1 / (2 * M); F = {}
F['1/(2 M^2)'] = (1 / (2 * M**2), qmax); F['flat'] = (np.ones(n), qmax); F['6x(1-x)+0.2, smaller atoms'] = ((6 * x * (1 - x) + .2) / 1.2, .6 * qmax); F['tilted'] = (.5 + x, qmax)
if __name__ == '__main__':
    for name, (w, q) in F.items():
        w = w / w.mean(); mu = w * q; phi = mu**(2 / 3); I = phi.mean(); phi = phi / I; Phi = (np.cumsum(phi) - phi / 2) / n; b = np.cumsum(mu) / n - (mu * (1 - x)).mean(); limit = I**3 / 12; out = []
        def blend(th, m): y = np.interp((th + np.arange(m)) / m, Phi, x); return y, np.interp(y, x, w) / (m * np.interp(y, x, phi))
        def error(th, m, total):
            y, v = blend(th, m); v = v / v.sum() if total else v; qv = v * np.interp(y, x, q); B = np.zeros(n); np.add.at(B, np.minimum((y * n).astype(int), n - 1), qv); return m * m * ((np.cumsum(B) - (qv * (1 - y)).sum() - b)**2).mean()
        for m in (10, 40, 160):
            T = lambda th: blend(th, m)[1].sum() - 1; g = np.linspace(.001, .999, 41); t = [T(a) for a in g]; i = next((i for i in range(40) if t[i] * t[i + 1] <= 0), None); th = g[int(np.argmin(np.abs(t)))] if i is None else brentq(T, g[i], g[i + 1])
            out.append((round(th, 3), f'{T(th):.0e}', round(error(th, m, True), 5), [round(error(a, m, False), 5) for a in (.05, .3, .8)]))
        print(f'{name:<28} limit {limit:.5f}'); [print('   m', m, 'theta, total weight - 1, m^2 error there, at three other theta:', *o) for m, o in zip((10, 40, 160), out)]
        assert abs(out[-1][2] / limit - 1) < .02 and max(abs(e / limit - 1) for e in out[-1][3]) < .03 and limit <= 1 / 24 + 1e-6
    print('all hold')
