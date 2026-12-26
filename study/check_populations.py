"""Unregistered checks of study_populations.py on 2019: library AUROC, the calibration identity, rates learned on other households,
and whether the more-informative condition fails where a calibrated ranking reverses."""
import json, time
from multiprocessing import Pool
import numpy as np, pandas as pd
from sklearn.metrics import roc_auc_score
import prepare as base
from groups_lib import *
from study_populations import H
def job(i):
    h = H[i]; r = json.load(open('results/populations_2019.json'))[i]; d = pd.read_pickle('data/adults_2019.pkl'); y = (d.PINCP > 50000).to_numpy().astype(int); names, g = np.unique(groupings(d)[h[1]], return_inverse=True); W = d.PWGTP.to_numpy().astype(float); R = np.load('data/pop_raw_2019.npz'); K = len(names)
    d18 = base.load(None, 'data/adults.pkl'); c = base.split(d18.ST.to_numpy()) == 1; g18 = np.unique(groupings(d18)[h[1]], return_inverse=True)[1][c]; y18, w18 = (d18.PINCP > 50000).to_numpy().astype(int)[c], d18.PWGTP.to_numpy().astype(float)[c]; A, B, gr = (h[3], h[4], h[5]) if h[0] == 'C' else (h[2], h[3], h[4]); m = np.ones(len(y), bool) if gr is None else np.isin(g, gr); out = [h[0], h[1], str(A), str(B)]; S = []
    for q in (A, B):
        if h[0] == 'C': cat = np.digitize(calibrate(R[h[2] + '|c'], y18, w18, g18, R[h[2] + '|t'], g, True), q); t = pd.DataFrame(dict(g=g, c=cat, w=W, wy=W * y)); s = t.groupby(['g', 'c'])[['w', 'wy']].transform('sum'); S.append((s.wy / s.w).to_numpy()); 
        else: n, v = q.split('|'); S.append(calibrate(R[n + '|c'], y18, w18, g18, R[n + '|t'], g, v == 'local'))
    u = [roc_auc_score(y[m], s[m], sample_weight=W[m]) for s in S]; gmin = min(roc_auc_score(y[g == k], S[0][g == k], sample_weight=W[g == k]) - roc_auc_score(y[g == k], S[1][g == k], sample_weight=W[g == k]) for k in range(K)); assert abs(u[1] - u[0] - r['win']) < 1e-9 and abs(gmin - r['min_margin']) < 1e-9; out.append(f'library agrees: win {u[1] - u[0]:+.4f}, smallest margin {gmin:+.4f}')
    if h[0] == 'C':
        p = np.average(y[m], weights=W[m])
        for s, a in zip(S, u):
            v, i = np.unique(s[m], return_inverse=True); b = np.bincount(i, W[m]); b /= b.sum(); assert abs(.5 + (b @ abs(v[:, None] - v) @ b) / (4 * p * (1 - p)) - a) < 1e-9
        # rates learned on the other half of the households
        hh = pd.read_pickle('data/households_2019.pkl').hh.to_numpy(); f = np.random.default_rng(0).integers(0, 2, hh.max() + 1)[hh]; D = []
        cats = [np.unique(s + 10 * g, return_inverse=True)[1] for s in S]
        for t in (0, 1):
            s2 = [(np.bincount(q[f != t], (W * y)[f != t], q.max() + 1) / np.maximum(np.bincount(q[f != t], W[f != t], q.max() + 1), 1e-9))[q] for q in cats]; e = f == t; z = [roc_auc_score(y[m & e], s[m & e], sample_weight=W[m & e]) for s in s2]; k = min(roc_auc_score(y[(g == k) & e], s2[0][(g == k) & e], sample_weight=W[(g == k) & e]) - roc_auc_score(y[(g == k) & e], s2[1][(g == k) & e], sample_weight=W[(g == k) & e]) for k in range(K)); D.append((z[1] - z[0], k))
        out.append('rates from other households: win ' + ', '.join(f'{x[0]:+.4f}' for x in D) + '; smallest margin ' + ', '.join(f'{x[1]:+.4f}' for x in D)); fail = []
        for k in range(K):                                        # smallest value over t of E|A - t| - E|B - t|; negative means A is not more informative there
            q = W[g == k] / W[g == k].sum(); t = np.unique(np.r_[S[0][g == k], S[1][g == k]]); e = [np.bincount(np.searchsorted(t, s[g == k]), q, len(t)) @ abs(t[:, None] - t) for s in S]; fail.append((e[0] - e[1]).min())
        out.append('A more informative in ' + f'{sum(x >= -1e-12 for x in fail)} of {K} groups; in the two groups of the blend: {[round(float(fail[k]), 4) for k in gr]}')
        lose = [int(names[k]) for k in range(K) if roc_auc_score(y[g == k], S[0][g == k], sample_weight=W[g == k]) < roc_auc_score(y[g == k], S[1][g == k], sample_weight=W[g == k])]; out.append(f'groups where A loses: {lose}; rates by group: ' + ' | '.join(str([round(float(x), 3) for x in np.unique(s[g == k])]) for k in gr for s in S))
    return out
if __name__ == '__main__':
    t = time.time()
    with Pool(4) as pool:
        for o in pool.map(job, range(len(H)), chunksize=1): print(*o[:4]); [print('    ', x) for x in o[4:]]
    print(f'{time.time() - t:.0f}s')
