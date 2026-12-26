"""Search on 2018 only: risk categories of one model, each category scored by its own observed rate in its group, so the score is
calibrated in every group. The blend is a population that exists: two groups together, in their real proportions."""
import json, sys, time
from multiprocessing import Pool
import numpy as np
from groups_lib import *
from groups_search import setup
from bands_search import SETS
def cells(cat, y, W, g, K, L):
    """scores = weighted outcome rate of the category in the group"""
    i = g * L + cat; n = np.bincount(i, W, K * L); r = np.bincount(i, W * y, K * L) / np.maximum(n, 1e-12); return r[i]
def job(a):
    gname, model = a; t = time.time(); d, y, part = setup(); h = np.load('data/households_2018.npy'); G = np.unique(groupings(d)[gname], return_inverse=True)[1]; W = d.PWGTP.to_numpy().astype(float); c, e = part == 1, part >= 2; R = np.load('data/groups_raw_2018.npz'); o = np.r_[np.flatnonzero(c), np.flatnonzero(e)]; raw = np.r_[R[model + '|c'], R[model + '|t']]
    st = calibrate(R[model + '|c'], y[c], W[c], G[c], raw, G[o], True); y, W, G, h = y[o], W[o], G[o], h[o]; S = Sample(y, G, W, h); K = S.K; Pd = S.p * (1 - S.p); sco = {}; X = np.empty((len(SETS), K, K))
    for m, q in enumerate(SETS): X[m] = S.cross(cells(np.digitize(st, q), y, W, G, K, len(q) + 1)); 
    A = np.array([np.diag(x) / Pd for x in X]); i, j = np.triu_indices(K, 1); sh = S.share; w = sh[i] / (sh[i] + sh[j]); v = 1 - w; P = np.outer(S.p, 1 - S.p); P = (P + P.T) / 2; pw = w * S.p[i] + v * S.p[j]; den = pw * (1 - pw); V = np.array([w * w * x[i, i] + v * v * x[j, j] + w * v * (x[i, j] + x[j, i]) for x in X]) / den; cand = []; dom = n = 0
    for a in range(len(SETS)):
        B = np.flatnonzero((A[a] - A).min(1) > 3e-4); dom += len(B)
        if len(B): D = V[B] - V[a]; m = D.argmax(1); f = D.max(1); n += (f > 1e-4).sum(); cand += [(min(f[k], (A[a] - A[B[k]]).min()), a, B[k], m[k], f[k]) for k in np.flatnonzero(f > 3e-4)]
    cand.sort(reverse=True); res = []; C = {}
    for _, a, b, m, f in cand[:30]:
        for q in (a, b):
            if q not in C: s = cells(np.digitize(st, SETS[q]), y, W, G, K, len(SETS[q]) + 1); C[q] = (s, *S.singles(s))
        dl = C[a][1] - C[b][1]; zs = (dl / S.se_groups(C[a][2] - C[b][2])).min(); u = np.zeros(K); u[i[m]] = w[m]; u[j[m]] = v[m]; (x, hx), (z, hz) = S.influence(C[a][0], u), S.influence(C[b][0], u); res.append(dict(grouping=gname, model=model, A=SETS[a], B=SETS[b], groups=[int(i[m]), int(j[m])], share=float(w[m]), z_groups=float(zs), min_margin=float(dl.min()), win=float(z - x), z=float((z - x) / S.se(hz - hx)), auroc=[float(x), float(z)]))
    return gname, model, K, dom, int(n), res, time.time() - t
if __name__ == '__main__':
    t = time.time(); J = [(g, m) for g in ('occupation', 'education', 'age', 'employer', 'hours', 'marital', 'sex-education', 'state') for m in ('boost:all', 'logit:all', 'boost:3')]
    with Pool(4) as pool: R = pool.map(job, J, chunksize=1)
    A = sorted([r for q in R for r in q[5]], key=lambda r: -min(r['z_groups'], r['z'])); json.dump(A, open('results/bands_union_2018.json', 'w'), indent=1); print('dominating pairs', sum(q[3] for q in R), 'reversed on a real union of two groups', sum(q[4] for q in R))
    for g in dict.fromkeys(j[0] for j in J):
        for r in [r for r in A if r['grouping'] == g][:4]: print(f"{g} {r['model']} A {r['A']} > B {r['B']}: groups z {r['z_groups']:.1f}, margin from {r['min_margin']:.4f} | groups {r['groups']} share {r['share']:.2f}: B wins by {r['win']:.4f}, z {r['z']:.1f}")
    s = sorted([r for r in json.load(open('results/groups_search_2018.json')) if r['grouping'] == 'state'], key=lambda r: -min(r['z_groups'], r['z_pair'])); print('states, survey weights:')
    for r in s[:10]: print(f"  {r['A']} > {r['B']}: groups z {r['z_groups']:.1f}, margin from {r['min_margin']:.4f} | blend {r['w']} win {r['pair']:.4f} z {r['z_pair']:.1f}")
    print(f'{time.time() - t:.0f}s')
