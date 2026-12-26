"""Conic audit engine on the three synthetic families of engine.py. Every single group is an exact tie."""
import os, sys, time
import numpy as np
from multiprocessing import Pool
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'study')]
import engine
from blend_audit import audit

def cell(job):
    kind, K, n = job; rng = np.random.default_rng([K, len(kind)]); out = []
    for _ in range(n):
        a, b = engine.instance(rng, K, kind); Q = 2 * (a @ a.T - b @ b.T); t = time.time(); r = audit(Q, np.ones((K, K)), 5e-4)
        out.append((r['upper'] - r['best'], time.time() - t, (r['w'] > 1e-6).sum(), r['best']))
    o = np.array(out); assert (o[:, 0] < 1e-3).all(); return f'{kind:6s} K={K:3d}: certified to 1e-3 in {(o[:, 0] < 1e-3).sum()}/{n}, median {np.median(o[:, 1]):.2f}s, worst gap {o[:, 0].max():.1e}, groups in best blend {int(o[:, 2].min())}-{int(o[:, 2].max())}, hidden win up to {o[:, 3].max():.4f}'

if __name__ == '__main__':
    with Pool(3) as pool:
        for line in pool.imap(cell, [(k, K, 5 if K < 400 else 2) for K in (20, 50, 100, 200, 400) for k in ('smooth', 'mixed', 'rough')]): print(line, flush=True)
