"""Why did predictions P1 and P3 fail in 2018? Uses the 2018 discovery and confirmation parts only."""
import json, sys, time
from multiprocessing import Pool
import numpy as np
from run_audit import NAMES, certificate
from reversal_search import tables

def job(a):
    keep, v, m = a; S, y, g, st = tables('data/zoo_2018.npz', keep); K = len(st); n = np.bincount(g); p = np.bincount(g, y) / n; sc = float((1 / (2 * p * (1 - p))).max())
    full = certificate(S[f'{m}|{v}'], g, K, sc)[3]; rng = np.random.default_rng(0)
    # noise floor: same number of people, but every state's scores drawn from the pooled scores, so states do not differ at all
    pool = S[f'{m}|{v}']; z = [certificate(rng.choice(pool, len(pool)), g, K, sc)[3] for _ in range(3)]; return keep, v, m, full, float(np.mean(z)), sc
if __name__ == '__main__':
    t = time.time()
    with Pool(4) as pool: R = pool.map(job, [(k, v, m) for k in ((2,), (3,), (2, 3)) for v in ('global', 'local') for m in NAMES], chunksize=1)
    for k in ((2,), (3,), (2, 3)):
        for v in ('global', 'local'):
            q = [r for r in R if r[0] == k and r[1] == v]; print(f'parts {k} {v:6s}: certificate(4) median {np.median([r[3] for r in q]):.1e}, models below 1e-3: {sum(r[3] < 1e-3 for r in q)} of 8 | value if states did not differ at all: median {np.median([r[4] for r in q]):.1e}', [f'{r[2]} {r[3]:.1e}' for r in q] if k == (2, 3) else '')
    for o in (50000, 200000):
        for part in ('discovery', 'confirmation'):
            r = json.load(open(f'results/states_{o}_{part}.json')); h = {v: np.array([x['best'] - x['best1'] for x in q['pairs']]) for v, q in r['versions'].items()}
            print(o, part, {v: f'hidden(1) positive in {(x > 1e-6).sum()} of 56, above 1e-3 in {(x > 1e-3).sum()}, sum {x.sum():.3f}, max {x.max():.4f}' for v, x in h.items()})
    print(f'{time.time() - t:.0f}s')
