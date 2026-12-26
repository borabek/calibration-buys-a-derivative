"""Study S3b: reversals for populations that exist, with survey weights, and between scores calibrated in every group.
Hypotheses, models and calibration come from 2018. `prepare YEAR`, then `test YEAR`; 2018 is a dry run on data already used.
Every comparison uses the larger of two standard errors: households as the unit, and the 80 replicate weights of the Census Bureau."""
import json, os, sys, time, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
from scipy import sparse
from scipy.stats import norm
import prepare as base
from groups_lib import *
from bands_union import cells
from study_2019 import holm, load_2019
# family P: A calibrated for everybody, B in each group (or as marked); the blend is the whole working population
P = [('occupation', 'boost:3|global', 'boost:age-hours|local'), ('age', 'logit:occ-hours|global', 'logit:occ-edu|local'), ('age', 'boost:occ-hours|global', 'boost:occ-sex|local'), ('hours', 'boost:age-edu|global', 'logit:edu-hours|local'), ('marital', 'boost:edu-hours|global', 'logit:edu-hours|local')]
# family S: states; the blend is the population of the District of Columbia and South Dakota together
S_ = [('state', 'logit:3+mar|global', 'logit:edu-hours|local'), ('state', 'logit:3+mar|global', 'boost:age-edu|local')]
# family C: categories of one model, each scored by its own outcome rate in its group; the blend is two groups together
C = [('employer', 'boost:3', (.1, .9), (.8, .9), (3, 6)), ('employer', 'boost:3', (.6, .7, .8), (.05, .8), (1, 5)), ('age', 'logit:all', (.05, .3, .8), (.2, .3, .4), (1, 9)), ('age', 'logit:all', (.05, .4), (.2, .3), (1, 6)), ('age', 'logit:all', (.05, .1, .7), (.3,), (1, 3))]
H = [('P', *h, None) for h in P] + [('S', *h, (8, 41)) for h in S_] + [('C', *h) for h in C]
MODELS = sorted({m.split('|')[0] for h in P + S_ for m in h[1:3]} | {h[1] for h in C}); REP = [f'PWGTP{i}' for i in range(1, 81)]
def source(year):
    d = base.load(None, 'data/adults.pkl') if year == 2018 else load_2019(); keep = np.flatnonzero(base.split(d.ST.to_numpy()) >= 1) if year == 2018 else np.arange(len(d)); return d.iloc[keep], keep
def fit(a):
    name, year = a; d = base.load(None, 'data/adults.pkl'); part = base.split(d.ST.to_numpy()); y = (d.PINCP > 50000).to_numpy().astype(int); tr = np.random.default_rng(base.SEED + 1).permutation(np.flatnonzero(part == 0))[:200000]; r = raw_scores(name, d, y, tr, [d.iloc[part == 1], source(year)[0]]); return name, r[0].astype(np.float32), r[1].astype(np.float32)
def replicates(a):
    path, name = a; cols = ['AGEP', 'PINCP', 'WKHP', 'PWGTP'] + REP; out = []
    with zipfile.ZipFile(path) as z, z.open(name) as f:
        for d in pd.read_csv(f, usecols=cols, chunksize=400000, dtype={c: np.int16 for c in REP}): out.append(d.loc[(d.AGEP > 16) & (d.PINCP > 100) & (d.WKHP > 0) & (d.PWGTP >= 1), REP].to_numpy(np.int16))
    return np.concatenate(out)
def prepare(year):
    path = {2018: 'data/acs_pums_2018/csv_pus.zip', 2019: 'data/acs2019/csv_pus.zip'}[year]; names = sorted(n for n in zipfile.ZipFile(path).namelist() if n.lower().endswith('.csv')); d, keep = source(year)
    with Pool(4) as pool: rep = pool.map_async(replicates, [(path, n) for n in names], chunksize=1); R = pool.map(fit, [(m, year) for m in MODELS], chunksize=1); W = np.concatenate(rep.get())
    W = W[keep]; assert len(W) == len(d); np.save(f'data/replicates_{year}.npy', W); np.savez(f'data/pop_raw_{year}.npz', **{f'{n}|{k}': v for n, c, t in R for k, v in (('c', c), ('t', t))})
def auc(pos, neg): return (pos * (np.cumsum(neg, -1) - neg / 2)).sum(-1) / (pos.sum(-1) * neg.sum(-1))
def job(a):
    year, h = a; fam, gname, A, B, groups = h if h[0] != 'C' else (h[0], h[1], h[3], h[4], h[5]); d, keep = source(year); y = (d.PINCP > 50000).to_numpy().astype(int); names, g = np.unique(groupings(d)[gname], return_inverse=True); W = d.PWGTP.to_numpy().astype(float); hh = np.load('data/households_2018.npy')[keep] if year == 2018 else pd.read_pickle('data/households_2019.pkl').hh.to_numpy()
    d18 = base.load(None, 'data/adults.pkl'); c = base.split(d18.ST.to_numpy()) == 1; n18, g18 = np.unique(groupings(d18)[gname], return_inverse=True); assert (names == n18).all(); y18, w18, g18 = (d18.PINCP > 50000).to_numpy().astype(int)[c], d18.PWGTP.to_numpy().astype(float)[c], g18[c]; R = np.load(f'data/pop_raw_{year}.npz'); K = len(names); Sm = Sample(y, g, W, hh); use = np.ones(K, bool) if groups is None else np.isin(np.arange(K), groups); sc, codes, tabs = [], [], []; T = np.c_[W, np.load(f'data/replicates_{year}.npy')].astype(np.float64)
    if fam == 'C': st = calibrate(R[h[2] + '|c'], y18, w18, g18, R[h[2] + '|t'], g, True)
    for m in (A, B):
        if fam == 'C': cat = np.digitize(st, m); L = len(m) + 1; s = cells(cat, y, W, g, K, L)
        else: n, v = m.split('|'); s = calibrate(R[n + '|c'], y18, w18, g18, R[n + '|t'], g, v == 'local'); cat = np.unique(s, return_inverse=True)[1]; L = cat.max() + 1
        i = g * L + cat; M = sparse.csr_matrix((np.ones(len(y)), (np.r_[i][:] + K * L * (1 - y), np.arange(len(y)))), shape=(2 * K * L, len(y))); t = (M @ T).reshape(2, K, L, 81); sc.append(s); tabs.append(t)
    def theta(r):                                                 # margins of A in each group, win of B on the blend, for weight column r
        out = []
        for t in tabs:
            pos, neg = t[0, :, :, r], t[1, :, :, r]
            if fam == 'C':                                        # categories are ranked by their own rates, estimated again for every weight column
                q = pos / np.maximum(pos + neg, 1e-12); o = np.argsort(q, 1, kind='stable'); a = auc(np.take_along_axis(pos, o, 1), np.take_along_axis(neg, o, 1)); o = np.argsort(q[use].ravel(), kind='stable'); u = auc(pos[use].ravel()[o], neg[use].ravel()[o])
            else: a = auc(pos, neg); u = auc(pos[use].sum(0), neg[use].sum(0))
            out.append(np.r_[a, u])
        return np.r_[out[0][:-1] - out[1][:-1], out[1][-1] - out[0][-1]], out[0][-1], out[1][-1]
    e, ua, ub = theta(0); se_rep = np.sqrt(4 / 80 * sum((theta(r)[0] - e)**2 for r in range(1, 81))); (a1, h1), (a2, h2) = Sm.singles(sc[0]), Sm.singles(sc[1]); v = np.where(use, Sm.share, 0); v /= v.sum(); (x, hx), (z, hz) = Sm.influence(sc[0], v), Sm.influence(sc[1], v); assert np.allclose(np.r_[a1 - a2, z - x], e, atol=1e-9); se_hh = np.r_[Sm.se_groups(h1 - h2), Sm.se(hz - hx)]; zz = e / np.maximum(se_rep, se_hh); err = [float(max(abs(np.bincount(g, Sm.q * (s - y), K)))) for s in sc]
    return dict(family=fam, grouping=gname, model=h[2] if fam == 'C' else None, A=A, B=B, blend='everybody' if groups is None else [int(names[i]) for i in groups], share=[round(float(v[i]), 3) for i in np.flatnonzero(use)] if groups else None, groups=K, smallest_group=int(np.bincount(g).min()), groups_won=int((e[:-1] > 0).sum()), min_margin=float(e[:-1].min()), median_margin=float(np.median(e[:-1])), z_groups=float(zz[:-1].min()), auroc_A=float(ua), auroc_B=float(ub), win=float(e[-1]), se_households=float(se_hh[-1]), se_replicates=float(se_rep[-1]), z_blend=float(zz[-1]), p=float(norm.sf(zz.min())), largest_mean_error_in_a_group=err)
def test(year):
    name = f'results/populations_{year}.json'; assert year == 2018 or not os.path.exists(name), 'the test is run once'; t = time.time()
    with Pool(3) as pool: R = pool.map(job, [(year, h) for h in H], chunksize=1)
    need = dict(P=4, S=1, C=3)
    for f in 'PSC':
        q = [r for r in R if r['family'] == f]
        for r, x in zip(q, holm([r['p'] for r in q])): r['holm'] = float(x); print(f"{f} {r['grouping']} {r['model'] or ''} A={r['A']} B={r['B']} on {r['blend']} {r['share'] or ''}: A ahead in {r['groups_won']}/{r['groups']}, from {r['min_margin']:.4f} (z {r['z_groups']:.1f}); blend {r['auroc_A']:.4f} against {r['auroc_B']:.4f}, B wins by {r['win']:+.4f} (z {r['z_blend']:.1f}; errors {r['se_households']:.5f}, {r['se_replicates']:.5f}); corrected p {r['holm']:.2g}; mean error in a group at most {max(r['largest_mean_error_in_a_group']):.3f}")
        s = sum(r['holm'] < .05 for r in q); print(f"{f}: {s} of {len(q)} significant, needs {need[f]} ->", 'HOLDS' if s >= need[f] else 'FAILS')
    json.dump(R, open(name, 'w'), indent=1); print(f'{time.time() - t:.0f}s')
if __name__ == '__main__': {'prepare': prepare, 'test': test}[sys.argv[1]](int(sys.argv[2]))
