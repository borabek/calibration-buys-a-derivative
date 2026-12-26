"""Averages instead of levels do not lower the constant 1/3. Unit: the distance of two levels, on a stretch where F_w(s) = s.
The step functions G_y rise by one at 2i + y and 2i + 2 - y. Tested here: their mean over y is s; G_y(s) - s is odd about every integer, so every even average centred at an integer agrees with that of s; the mean square of G_y(s) - s is 1/6, the value of the method of levels.
Three even weights are tested as examples: a point, a box and a triangle."""
import numpy as np
n = 1000; h = 1 / n; s = np.arange(-6 * n, 6 * n) * h + h / 2; Y = (np.arange(n) + .5) / n + h / 7; i = np.arange(-8, 9); E = np.empty((n, len(s)))
for a, y in enumerate(Y): J = np.sort(np.r_[2 * i + y, 2 * i + 2 - y]); E[a] = np.searchsorted(J, s, side='right') - np.searchsorted(J, 0.) - s
mid = np.abs(s) < 4; bias = np.abs(E[:, mid].mean(0)).max(); square = (E[:, mid] ** 2).mean(); worst = 0
for c in range(-3, 4):
    r = np.arange(2 * n); up, down = E[:, (c + 6) * n + r], E[:, (c + 6) * n - 1 - r]; x = (r + .5) * h
    for K in (x < 2 * h, x < .7, np.maximum(0, 1.6 - x)): worst = max(worst, np.abs(((up + down) * K).sum(1) / (2 * K.sum())).max())
print(f'mean over y off by at most {bias:.1e}; even averages off by at most {worst:.1e}; mean square {square:.5f}, 1/6 = {1 / 6:.5f}')
assert bias < 2e-3 and worst < 1e-3 and abs(square - 1 / 6) < 1e-3
