"""Study E2, step 2: audit all ordered pairs of models on one part of the data (2 discovery, 3 confirmation)."""
import json, os, sys, time
from multiprocessing import Pool
import numpy as np
from blend_audit import audit, cross_matrix, pairs, pencil, triples, value
NAMES = ['logistic', 'logistic-3', 'naive-bayes', 'tree-6', 'forest', 'extra-trees', 'boosting', 'neural-net']

def ece(s, y, bins=10):
    """binned calibration error with equal-count bins; biased upwards in small samples"""
    o = np.argsort(s, kind='stable'); return sum(abs(y[i].mean() - s[i].mean()) * len(i) for i in np.array_split(o, bins)) / len(s)

def certificate(s, g, K, scale, kmax=8, N=4000):
    """adaptive certificate for model B in AUROC: radius^2 of the state score curves around r = k-2 principal directions, times scale"""
    t = (np.arange(N) + .5) / N; F = np.array([np.searchsorted(np.sort(s[g == i]), t, side='right') / (g == i).sum() for i in range(K)])
    c = F - F.mean(0); V = np.linalg.svd(c, full_matrices=False)[2]
    return [float(((c - c @ V[:k - 2].T @ V[:k - 2])**2).mean(1).max() * scale) if k >= 2 else None for k in range(1, kmax + 1)]

def one(job):
    a, b, XA, XB, p = job; U, P = pencil(XA, XB, p); t = time.time()
    single = np.diag(U) / np.diag(P); b2, w2 = pairs(U, P); b3, w3 = triples(U, P, None); r = audit(U, P, 2e-5)
    if b3 > r['best']: r['best'], r['w'] = b3, w3
    w = r['w']; w = np.where(w < 1e-9, 0, w)
    return dict(A=a, B=b, best1=float(single.max()), best2=b2, best3=b3, best=float(r['best']), upper=float(max(r['upper'], r['best'])),
                support=int((w > 1e-6).sum()), w=w.tolist(), w2=w2.tolist(), nodes=r['nodes'], sec=time.time() - t)

if __name__ == '__main__':
    outcome, part = int(sys.argv[1]), int(sys.argv[2]); d = np.load(f'data/scores_{outcome}.npz'); keep = d['part'] == part
    y = d['y'][keep]; states, g = np.unique(d['state'][keep], return_inverse=True); K = len(states); n = np.bincount(g); p = np.bincount(g, y) / n
    scale = float((1 / (2 * p * (1 - p))).max()); res = dict(outcome=outcome, part=part, states=states.tolist(), n=n.tolist(), prevalence=p.tolist(), versions={})
    with Pool(5) as pool:
        for v in ('global', 'local'):
            t = time.time(); S = {m: d[f'{m}|{v}'][keep] for m in NAMES}; X = {m: cross_matrix(np.unique(s, return_inverse=True)[1], y, g, K) for m, s in S.items()}
            jobs = [(a, b, X[a], X[b], p) for a in NAMES for b in NAMES if a != b]; out = pool.map(one, jobs, chunksize=1)
            res['versions'][v] = dict(pairs=out, certificate={m: certificate(S[m], g, K, scale) for m in NAMES},
                ece={m: [float(ece(S[m][g == i], y[g == i])) for i in range(K)] for m in NAMES},
                auroc={m: [float(X[m][i, i] / (p[i] * (1 - p[i]))) for i in range(K)] for m in NAMES}, X={m: X[m].tolist() for m in NAMES})
            print(f'{v}: {time.time() - t:.0f}s, slowest pair {max(o["sec"] for o in out):.1f}s, not certified to 2e-4: {sum(o["upper"] - o["best"] > 2e-4 for o in out)}', flush=True)
    os.makedirs('results', exist_ok=True); name = f'results/states_{outcome}_{"discovery" if part == 2 else "confirmation"}.json'
    assert part == 2 or not os.path.exists(name), 'the confirmation part is scored once'
    json.dump(res, open(name, 'w')); print('wrote', name)
