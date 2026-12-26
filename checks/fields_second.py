"""Second program for study S12. It shares no code with study/fields.py. It reads the stored scores, not the tables, and computes every AUROC by sorting people with weights.
1  the AUROC of all models, with today's weights, against results/fields_*.json          2  the win on every stored blend, 448 near and 448 best
3  the reversals: the win in every single group and on the blend, in exact fractions. Ties count one half."""
import json, os, sys, time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import numpy as np
def auroc(s, y, c):
    """weighted share of pairs in the right order, by one pass over the sorted scores"""
    o = np.argsort(s, kind='stable'); s, y, c = s[o], y[o], c[o]; first = np.r_[True, s[1:] != s[:-1]]; block = np.cumsum(first) - 1; neg = np.bincount(block, c * (y == 0)); pos = np.bincount(block, c * (y == 1)); return (pos * (np.cumsum(neg) - neg / 2)).sum() / (pos.sum() * neg.sum())
def exact(s, y, g, names, v):
    """the same in whole numbers: twice the number of pairs won, for every pair of groups, then the blend with v as fractions"""
    u, r = np.unique(s, return_inverse=True); K = len(names); pos, neg = [np.stack([np.bincount(r[(g == h) & (y == e)], minlength=len(u)) for h in names]).astype(np.int64) for e in (1, 0)]; below = 2 * np.cumsum(neg, 1) - neg; W = pos @ below.T; n = [int(x) for x in (pos + neg).sum(1)]; P, N = pos.sum(1), neg.sum(1); idx = [h for h in range(K) if v[h]]
    top = sum(v[a] / n[a] * v[b] / n[b] * int(W[a, b]) for a in idx for b in idx); return top / (2 * sum(v[a] / n[a] * int(P[a]) for a in idx) * sum(v[b] / n[b] * int(N[b]) for b in idx))
if __name__ == '__main__':
    t0 = time.time(); worst = [0., 0.]; count = [0, 0]; found = []
    for field in ('uk', 'us', 'loans'):
        if not os.path.exists(f'data/fields/scores_{field}.npz'): sys.exit('needs data/fields')
        Z = np.load(f'data/fields/scores_{field}.npz'); O = json.load(open(f'results/fields_{field}.json')); y = Z['y']; assert len(y) == O['target']
        for tag, part in O['parts'].items():
            _, k, v = tag.split(); g = Z[k]; names = np.array(part['names']); m = np.isin(g, names); gi = np.searchsorted(names, g[m]); assert (names[gi] == g[m]).all(); n = np.bincount(gi); ym = y[m]; X = {a: Z[f'{a}|global' if v == 'global' else f'{a}|local|{k}'][m] for a in part['auc']}; one = np.ones(m.sum())
            with ThreadPoolExecutor(4) as pool:
                for a, x in zip(part['auc'], pool.map(lambda a: auroc(X[a], ym, one), part['auc'])): worst[0] = max(worst[0], abs(x - part['auc'][a])); count[0] += 1
                def test(job):
                    r, kind = job; c = (np.array(r[kind + '_v']) / n)[gi]; return abs(auroc(X[r['B']], ym, c) - auroc(X[r['A']], ym, c) - r[kind])
                e = list(pool.map(test, [(r, kind) for r in part['runs'] for kind in ('near', 'best')])); worst[1] = max(worst[1], max(e)); count[1] += len(e)
            for r in part['runs']:
                if r['wins'] == 0 and r['best'] > 1e-6:
                    w = [Q(round(z * 1000), 1000) for z in r['best_v']]; tot = sum(w); w = [z / tot for z in w]; A, B = X[r['A']], X[r['B']]; e = lambda v: exact(B, ym, g[m], names, v) - exact(A, ym, g[m], names, v)
                    single = [e([Q(i == h) for i in range(len(names))]) for h in range(len(names))]; win = e(w); found.append((tag, r['A'], r['B'], len(names), float(max(single)), float(win), {str(names[i]): float(w[i]) for i in range(len(w)) if w[i]})); assert max(single) <= 0 and win > 0, found[-1]
    print(f'{count[0]} AUROC values, largest difference {worst[0]:.1e}; {count[1]} wins on stored blends, largest difference {worst[1]:.1e}'); assert max(worst) < 1e-9
    for t, a, b, K, s, w, v in found: print(f'{t}: {a} is ahead of {b} in all {K} groups, by at least {-s:.6f}, and behind on a blend by {w:.6f}, weights {v} (exact fractions)')
    print(f'{time.time() - t0:.0f} s')
