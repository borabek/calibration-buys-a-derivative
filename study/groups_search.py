"""Search on 2018 only. fit: raw scores of all models. search: reversals for every grouping, with survey weights."""
import json, sys, time
from multiprocessing import Pool
import numpy as np
import prepare as base
from blend_audit import pairs, pencil
from groups_lib import *
def setup():
    d = base.load(None, 'data/adults.pkl'); part = base.split(d.ST.to_numpy()); return d, (d.PINCP > 50000).to_numpy().astype(int), part
def fit(name):
    d, y, part = setup(); rng = np.random.default_rng(base.SEED + 1); tr = rng.permutation(np.flatnonzero(part == 0))[:200000]; r = raw_scores(name, d, y, tr, [d.iloc[part == 1], d.iloc[part >= 2]]); return name, r[0].astype(np.float32), r[1].astype(np.float32)
def search(gname):
    t = time.time(); d, y, part = setup(); h = np.load('data/households_2018.npy'); G = np.unique(groupings(d)[gname], return_inverse=True)[1]; W = d.PWGTP.to_numpy().astype(float); c, e = part == 1, part >= 2; R = np.load('data/groups_raw_2018.npz'); S = Sample(y[e], G[e], W[e], h[e]); sc, X, I = {}, {}, {}
    for m in model_list():
        rc, rt = R[m + '|c'], R[m + '|t']
        for v in ('global', 'local'): s = calibrate(rc, y[c], W[c], G[c], rt, G[e], v == 'local'); k = f'{m}|{v}'; sc[k] = s; X[k] = S.cross(s); a, z = S.singles(s); I[k] = a, z.astype(np.float32)
    out = []; dom = 0; nat = S.share
    for a in sc:
        for b in sc:
            if a == b: continue
            dl = I[a][0] - I[b][0]
            if dl.min() <= 1e-9: continue
            dom += 1; U, P = pencil(X[a], X[b], S.p); f, w = pairs(U, P); fn = nat @ U @ nat / (nat @ P @ nat)
            if f < 1e-4 and fn < 1e-4: continue
            zs = (dl / S.se_groups(I[a][1].astype(float) - I[b][1])).min(); r = dict(grouping=gname, A=a, B=b, z_groups=float(zs), min_margin=float(dl.min()), median_margin=float(np.median(dl)))
            if zs < 1: continue
            for key, v in (('pair', w), ('all', nat)):
                D = v @ U @ v / (v @ P @ v)
                if D > 0: (x, hx), (u, hu) = S.influence(sc[a], v), S.influence(sc[b], v); r[key] = float(D); r['z_' + key] = float((u - x) / S.se(hu - hx)); 
            r['w'] = {int(i): round(float(w[i]), 3) for i in np.flatnonzero(w > 0)}; out.append(r)
    return gname, S.K, int(np.bincount(S.g).min()), dom, out, time.time() - t
if __name__ == '__main__':
    t = time.time(); household_ids('data/acs_pums_2018/csv_pus.zip', 'data/households_2018.npy')
    if sys.argv[1] == 'fit':
        with Pool(5) as pool: R = pool.map(fit, list(model_list()), chunksize=1)
        np.savez('data/groups_raw_2018.npz', **{f'{n}|{k}': v for n, c, e in R for k, v in (('c', c), ('t', e))})
    else:
        with Pool(4) as pool: R = pool.map(search, sys.argv[2:] or ['state', 'occupation', 'education', 'age', 'employer', 'hours', 'marital', 'sex-education'], chunksize=1)
        A = [r for q in R for r in q[4]]; json.dump(A, open('results/groups_search_2018.json', 'w'), indent=1); key = lambda k: (lambda r: -min(r['z_groups'], r.get(k, -9)))
        show = lambda r: print(f"   {r['A']} > {r['B']}: groups z {r['z_groups']:.1f}, margin from {r['min_margin']:.4f}, median {r['median_margin']:.4f} | pair {r.get('pair', 0):.4f} z {r.get('z_pair', 0):.1f} {r['w']} | everybody {r.get('all', 0):.4f} z {r.get('z_all', 0):.1f}")
        for g, K, n, dom, o, s in R:
            loc = [r for r in o if r['A'].endswith('local') and r['B'].endswith('local')]; print(f'{g}: {K} groups, smallest {n}, dominating pairs {dom}, reversals {len(o)}, both calibrated in every group {len(loc)} ({s:.0f}s)')
            for r in sorted(loc, key=key('z_pair'))[:4]: show(r)
            print('  on the whole population:'); [show(r) for r in sorted([r for r in o if 'all' in r], key=key('z_all'))[:3]]
    print(f'{time.time() - t:.0f}s')
