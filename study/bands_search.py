"""Search on 2018 only: two risk categorisations of ONE model, both calibrated in every group, with survey weights.
A category gets the observed rate of its group in the calibration part. Can the one that ranks better in every group lose on a blend?"""
import itertools, json, sys, time
from multiprocessing import Pool
import numpy as np
from blend_audit import pairs, pencil
from groups_lib import *
from groups_search import setup
CUTS = [.05, .1, .2, .3, .4, .5, .6, .7, .8, .9]
SETS = [c for r in (1, 2, 3) for c in itertools.combinations(CUTS, r)]
def rates(b, y, W, g, K, L): n = np.bincount(g * L + b, W, K * L).reshape(K, L); return np.bincount(g * L + b, W * y, K * L).reshape(K, L) / np.maximum(n, 1e-9), n
def job(a):
    gname, model = a; t = time.time(); d, y, part = setup(); h = np.load('data/households_2018.npy'); G = np.unique(groupings(d)[gname], return_inverse=True)[1]; W = d.PWGTP.to_numpy().astype(float); c, e = part == 1, part >= 2; R = np.load('data/groups_raw_2018.npz'); sc, st = (calibrate(R[model + '|c'], y[c], W[c], G[c], r, g, True) for r, g in ((R[model + '|c'], G[c]), (R[model + '|t'], G[e])))
    S = Sample(y[e], G[e], W[e], h[e]); K = S.K; nat = S.share; sco, X = {}, {}; Pd = S.p * (1 - S.p)
    for q in SETS:
        L = len(q) + 1; r, n = rates(np.digitize(sc, q), y[c], W[c], G[c], K, L)
        for j in range(L): r[:, j] = np.where(n[:, j] > 0, r[:, j], S.p if L == 1 else (np.r_[0, q][j] + np.r_[q, 1][j]) / 2)
        s = r[G[e], np.digitize(st, q)]; sco[q] = s; X[q] = S.cross(s)
    A = np.array([np.diag(X[q]) / Pd for q in SETS]); out = []; dom = 0
    for i, a in enumerate(SETS):
        for j in np.flatnonzero((A[i] - A).min(1) > 1e-4):
            b = SETS[j]; dom += 1; U, P = pencil(X[a], X[b], S.p); f, w = pairs(U, P); fn = nat @ U @ nat / (nat @ P @ nat)
            if f > 1e-4: out.append((min(f, (A[i] - A[j]).min()), f, fn, (A[i] - A[j]).min(), i, j, w))
    out.sort(key=lambda r: -r[0]); pick = out[:25] + sorted([r for r in out if r[2] > 1e-4], key=lambda r: -min(r[2], r[3]))[:15]; res = []; C = {}
    for m, f, fn, mg, i, j, w in pick:
        a, b = SETS[i], SETS[j]
        for q in (a, b): C[q] = C.get(q) or S.singles(sco[q])
        dl = C[a][0] - C[b][0]; zs = (dl / S.se_groups(C[a][1] - C[b][1])).min(); r = dict(grouping=gname, model=model, A=a, B=b, z_groups=float(zs), min_margin=float(dl.min()), median_margin=float(np.median(dl)), w={int(k): round(float(w[k]), 3) for k in np.flatnonzero(w > 0)}, pair=float(f), all=float(fn))
        for key, v in (('pair', w), ('all', nat)): (x, hx), (u, hu) = S.influence(sco[a], v), S.influence(sco[b], v); r['z_' + key] = float((u - x) / S.se(hu - hx))
        res.append(r)
    return gname, model, K, dom, len(out), sum(r[2] > 1e-4 for r in out), res, time.time() - t
if __name__ == '__main__':
    t = time.time(); J = [(g, m) for g in ('occupation', 'education', 'age', 'employer', 'hours', 'marital', 'sex-education', 'state') for m in ('boost:all', 'logit:all')]
    with Pool(4) as pool: R = pool.map(job, J, chunksize=1)
    json.dump([r for q in R for r in q[6]], open('results/bands_search_2018.json', 'w'), indent=1)
    show = lambda r: print(f"   A cuts {r['A']} > B cuts {r['B']}: groups z {r['z_groups']:.1f}, margin from {r['min_margin']:.4f}, median {r['median_margin']:.4f} | pair {r['pair']:.4f} z {r['z_pair']:.1f} {r['w']} | everybody {r['all']:.4f} z {r['z_all']:.1f}")
    for g, m, K, dom, n, na, o, s in R:
        print(f'{g} {m}: {K} groups, dominating pairs {dom}, reversed on some blend {n}, reversed on the whole population {na} ({s:.0f}s)')
        for r in sorted(o, key=lambda r: -min(r['z_groups'], r['z_pair']))[:2]: show(r)
        for r in sorted([r for r in o if r['all'] > 0], key=lambda r: -min(r['z_groups'], r['z_all']))[:2]: print('   *', end=''); show(r)
    print(f'{time.time() - t:.0f}s')
