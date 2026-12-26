"""Sampling error for the states study (exploratory, not registered).

The blend is chosen on the discovery part and tested on the disjoint confirmation part, so it is a fixed blend there.
Claim tested for each ordered pair of models: Delta(w) > Delta(state) for EVERY one of the 51 states.
The claim is an intersection, so the largest of the 51 one-sided p-values is a valid p-value.
Variances use the influence function of the AUROC of a blend (DeLong's method with group weights).
"""
import json, sys
from multiprocessing import Pool
import numpy as np
from scipy.stats import norm
from blend_audit import cross_matrix
from run_audit import NAMES

def influence(codes, y, g, n, w):
    """AUROC of blend w and each person's centred influence, already divided by the size of the group"""
    L = codes.max() + 1; q = w[g] / n[g]; pos = np.bincount(codes, q * y, L); neg = np.bincount(codes, q * (1 - y), L)
    below = np.cumsum(neg) - neg / 2; above = pos.sum() - np.cumsum(pos) + pos / 2; P, Q = pos.sum(), neg.sum(); a = (pos @ below) / (P * Q)
    h = q * (np.where(y == 1, below[codes], above[codes]) - a * np.where(y == 1, Q, P)) / (P * Q)
    return a, h - (np.bincount(g, h, len(n)) / n)[g]

def job(args):
    outcome, v = args; d = np.load(f'data/scores_{outcome}.npz'); k = d['part'] == 3; y = d['y'][k].astype(int); g = np.unique(d['state'][k], return_inverse=True)[1]; n = np.bincount(g); K = len(n); E = np.eye(K)
    C = {m: np.unique(d[f'{m}|{v}'][k], return_inverse=True)[1] for m in NAMES}; pairs = json.load(open(f'results/states_{outcome}_discovery.json'))['versions'][v]['pairs']; out = []
    # single states: the influence of state i lives on state i only, so it is stored once per model
    own = {}
    for m in NAMES:
        h = np.zeros(len(y)); a = np.zeros(K)
        for i in range(K):
            j = np.flatnonzero(g == i); c = np.unique(C[m][j], return_inverse=True)[1]; a[i], h[j] = influence(c, y[j], np.zeros(len(j), int), np.array([len(j)]), np.ones(1))
        own[m] = a, h
    for o in pairs:
        if o['best'] - o['best1'] < 1e-3: continue
        w = np.array(o['w']); w = np.where(w < 1e-6, 0, w); w /= w.sum(); (aB, hB), (aA, hA) = (influence(C[o[x]], y, g, n, w) for x in 'BA'); h = hB - hA; s = own[o['B']][0] - own[o['A']][0]; hs = own[o['B']][1] - own[o['A']][1]
        vb = np.bincount(g, h * h, K); vs = np.bincount(g, hs * hs, K); cov = np.bincount(g, h * hs, K); se = np.sqrt(vb.sum() + vs - 2 * cov); th = aB - aA - s
        z = th / se; out.append(dict(outcome=outcome, version=v, A=o['A'], B=o['B'], discovery=o['best'] - o['best1'], blend=aB - aA, best1=s.max(), extra=th.min(), lower=(th - 1.645 * se).min(), p=float(norm.sf(z).max()), extra_own=float(th[w > 0].min()), lower_own=float((th - 1.645 * se)[w > 0].min()), p_own=float(norm.sf(z[w > 0]).max()), support=int((w > 0).sum())))
    return out

if __name__ == '__main__':
    with Pool(4) as pool: R = sum(pool.map(job, [(o, v) for o in (50000, 200000) for v in ('global', 'local')]), [])
    R.sort(key=lambda r: r['p']); m = len(R); hold = 0
    for key in ('p_own', 'p'):                                      # Holm over every comparison tested; `own` = only the states inside the blend
        R.sort(key=lambda r: r[key]); hold = 0
        for i, r in enumerate(R): hold = max(hold, min(1, (m - i) * r[key])); r['holm' + key[1:]] = hold
    json.dump(R, open('results/states_sampling_error.json', 'w'), indent=1)
    for o in (50000, 200000):
        for v in ('global', 'local'):
            q = [r for r in R if r['outcome'] == o and r['version'] == v]
            print(f"outcome > {o}, {v:6s}: {len(q)} blends chosen on discovery, {sum(r['extra'] > 0 for r in q)} beat all states on confirmation, {sum(r['p'] < .05 for r in q)} at one-sided 5%, {sum(r['holm'] < .05 for r in q)} after Holm over {m}; largest lower bound {max(r['lower'] for r in q):+.4f}")
            print(f"    against the states inside the blend only: {sum(r['extra_own'] > 0 for r in q)} beat them all, {sum(r['p_own'] < .05 for r in q)} at one-sided 5%, {sum(r['holm_own'] < .05 for r in q)} after Holm")
    for r in R[:14]: print(f"{r['outcome']} {r['version']} {r['B']} over {r['A']}: blend {r['blend']:.4f}, best state {r['best1']:.4f}, 95% lower bound of the extra {r['lower']:+.4f}, Holm p {r['holm']:.2g}, {r['support']} states; own states: extra {r['extra_own']:+.4f}, lower {r['lower_own']:+.4f}, Holm p {r['holm_own']:.2g}")
