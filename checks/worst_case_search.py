"""Hill climbing for the largest k^2 * sparsity gap at prevalence 1/2, perfect calibration."""
import numpy as np, sys, time
from common import *
k, n, seed = map(int, sys.argv[1:4]); rng = np.random.default_rng(seed); N = 16; x = np.linspace(0, 1, N + 1)
def score(A, B):
    a = np.array([curve(q) for q in A]); b = np.array([curve(q) for q in B]); Q = 2 * (a @ a.T - b @ b.T)
    f = face_maxima(Q); return f[-1] - f[k - 1]
top = 0; end = time.time() + 45
while time.time() < end:
    A = [random_law(rng, N, True) for _ in range(n)]; B = [random_law(rng, N, True) for _ in range(n)]; s = score(A, B); sig = .3; stall = 0
    while time.time() < end and stall < 700:
        A2, B2 = [q.copy() for q in A], [q.copy() for q in B]; T = (A2, B2)[rng.integers(2)]; i = rng.integers(n)
        q = T[i] * np.exp(sig * rng.normal(size=N + 1)); q[rng.integers(N + 1)] += sig * rng.random() ** 3; T[i] = tilt(q / q.sum(), x)
        if rng.random() < .3: T[i] = tilt(np.where(T[i] < .01, 0, T[i]) + 1e-12, x)
        t = score(A2, B2)
        if t > s: A, B, s, stall = A2, B2, t, 0; sig = min(.6, sig * 1.1)
        else: stall += 1; sig = max(.01, sig * .995)
    top = max(top, s)
print(f'k={k} groups={n} seed={seed} best k^2*gap = {top*k*k:.4f}   (proved: at most {min(.5, k * k / 3 / (k - 1) ** 2 if k > 1 else 1):.2f})'); assert top * k * k <= .5
