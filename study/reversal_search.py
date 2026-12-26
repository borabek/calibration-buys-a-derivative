"""Search for ranking reversals on 2018 data (development, not a test).

A reversal: A is better in EVERY state and B is better on some blend. Strength = the weaker of the two z-values:
the smallest z of A over B among the 51 states, and the z of B over A on the blend."""
import json, sys, time
import numpy as np
from blend_audit import cross_matrix, pencil, pairs
from sampling_error import influence

def tables(path, keep=None):
    d = np.load(path); k = np.ones(len(d['y']), bool) if keep is None else np.isin(d['part'], keep); y = d['y'][k].astype(int); states, g = np.unique(d['state'][k], return_inverse=True); o = np.argsort(g, kind='stable')
    return {f: d[f][k][o] for f in d.files if '|' in f}, y[o], g[o], states
def state_influence(s, y, g):
    K = g.max() + 1; a, h = np.zeros(K), np.zeros(len(y)); c = np.r_[0, np.cumsum(np.bincount(g))]
    for i in range(K): j = slice(c[i], c[i + 1]); m = c[i + 1] - c[i]; a[i], h[j] = influence(np.unique(s[j], return_inverse=True)[1], y[j], np.zeros(m, int), np.array([m]), np.ones(1))
    return a, h
def blend_z(sa, sb, y, g, w):
    n = np.bincount(g); k = w[g] > 0; ids = np.flatnonzero(w > 0); r = np.searchsorted(ids, g[k]); u = lambda s: np.unique(s[k], return_inverse=True)[1]
    (a, ha), (b, hb) = (influence(u(s), y[k], r, n[ids], w[ids] / w[ids].sum()) for s in (sa, sb)); return b - a, float(np.sqrt(((hb - ha)**2).sum()))

if __name__ == '__main__':
    t = time.time(); S, y, g, states = tables('data/zoo_2018.npz'); K = len(states); n = np.bincount(g); p = np.bincount(g, y) / n; start = np.r_[0, np.cumsum(n)][:-1]
    I = {m: state_influence(s, y, g) for m, s in S.items()}; X = {m: cross_matrix(np.unique(s, return_inverse=True)[1], y, g, K) for m, s in S.items()}; R = []; dom = same = 0
    for a in S:
        for b in S:
            d = I[a][0] - I[b][0]
            if a == b or d.min() <= 1e-9: continue
            dom += 1; same += a.split('|')[1] == b.split('|')[1]; f, w = pairs(*pencil(X[a], X[b], p))
            if f <= 1e-6: continue
            z = d / np.sqrt(np.add.reduceat((I[a][1] - I[b][1])**2, start)); D, se = blend_z(S[a], S[b], y, g, w); R.append(dict(A=a, B=b, z_states=float(z.min()), min_margin=float(d.min()), median_margin=float(np.median(d)), blend=D, z_blend=D / se, w={int(states[i]): round(float(w[i]), 3) for i in np.flatnonzero(w > 0)}))
    R.sort(key=lambda r: -min(r['z_states'], r['z_blend'])); json.dump(R, open('results/reversals_2018.json', 'w'), indent=1); print(f'{dom} ordered pairs with A strictly better in all {K} states ({same} within one calibration version); {len(R)} of them reverse on some blend')
    show = lambda r: print(f"  {r['A']} beats {r['B']} in every state (smallest z {r['z_states']:.1f}, margins from {r['min_margin']:.3f}, median {r['median_margin']:.3f}); loses by {r['blend']:.4f} (z {r['z_blend']:.1f}) on {r['w']}")
    for r in R[:16]: show(r)
    print('within one version:'); [show(r) for r in [r for r in R if r['A'].split('|')[1] == r['B'].split('|')[1]][:14]]; print(f'{time.time() - t:.0f}s')
