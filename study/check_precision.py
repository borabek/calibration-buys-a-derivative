"""Unregistered: does any verdict depend on the number format of the scores? The tests kept raw scores in single precision, and then
fitted the calibration curves in single precision too. That moves some steps of the curves. We compare double precision, single
precision, and double precision rounded to 8, 6 and 4 digits.
`states`: study S3c with its full analysis. `populations`: families P and S of study S3b, households as the unit. `categories`: family C,
full analysis."""
import json, sys, time
from multiprocessing import get_context
import numpy as np, pandas as pd
from scipy.stats import norm
import prepare as base
from groups_lib import *
from study_2019 import holm, load_2019
import study_states as Q
VAR = {'double': lambda x: x, 'single': lambda x: x.astype(np.float32), '8 digits': lambda x: np.round(x, 8), '6 digits': lambda x: np.round(x, 6), '4 digits': lambda x: np.round(x, 4)}
def fit(n): d, part, y = Q.dev(); tr = np.random.default_rng(base.SEED + 1).permutation(np.flatnonzero(part == 0))[:200000]; return n, raw_scores(n, d, y, tr, [d.iloc[part == 1], X])
def states(a): v, h = a; return Q.analyse(D, Q.CUT, {m.split('|')[0]: [VAR[v](x) for x in RAW[m.split('|')[0]]] for m in h[:2]}, h)
def pops(a):
    v, (gname, A, B) = a; e, part, y18 = Q.dev(); c = part == 1; n, g = np.unique(groupings(D)[gname], return_inverse=True); g18 = np.unique(groupings(e)[gname], return_inverse=True)[1][c]; w = D.PWGTP.to_numpy().astype(float); S = Sample((D.PINCP > 50000).to_numpy().astype(int), g, w, HH); s = []
    for m in (A, B): k, l = m.split('|'); r = [VAR[v](x) for x in RAW[k]]; s.append(calibrate(r[0], y18[c], e.PWGTP.to_numpy().astype(float)[c], g18, r[1], g, l == 'local'))
    (a1, h1), (a2, h2) = S.singles(s[0]), S.singles(s[1]); u = np.isin(n, (11, 46)) if gname == 'state' else np.ones(len(n), bool); b = np.where(u, S.share, 0); b /= b.sum(); (x, i), (z, j) = S.influence(s[0], b), S.influence(s[1], b); t = np.r_[(a1 - a2) / S.se_groups(h1 - h2), (z - x) / S.se(i - j)]
    return dict(A=A, B=B, groups_won=int((a1 > a2).sum()), min_margin=float((a1 - a2).min()), win=float(z - x), p=float(norm.sf(t.min())))
def cats(a):
    v, h = a; import study_populations as SP; old = np.load
    def load(f, *k, **q): return {n + s: VAR[v](RAW[n][i]) for n in RAW for i, s in ((0, '|c'), (1, '|t'))} if 'pop_raw' in str(f) else old(f, *k, **q)
    np.load = load
    try: return SP.job((2019, ('C', *h)))
    finally: np.load = old
if __name__ == '__main__':
    t0 = time.time(); ctx = get_context('fork'); mode = sys.argv[1]
    if mode == 'states': D = Q.load([2022, 2023]); H, f = Q.H, states
    elif mode == 'categories': from study_populations import C; D = load_2019(); H, f = C, cats
    else: from study_populations import P, S_; D = load_2019(); HH = pd.read_pickle('data/households_2019.pkl').hh.to_numpy(); H, f = P + S_, pops
    X = D[[c for c in D.columns if c in base.FEATURES]]; names = sorted({m.split('|')[0] for h in H for m in (h[:2] if mode == 'states' else h[1:2] if mode == 'categories' else h[1:])})
    with ctx.Pool(3) as p: RAW = dict(p.map(fit, names, chunksize=1))
    jobs = [(v, h) for v in VAR for h in H]
    with ctx.Pool(3) as p: R = p.map(f, jobs, chunksize=1)
    fam = [range(len(H))] if mode != 'populations' else [range(5), range(5, 7)]; out = {}
    for k, v in enumerate(VAR):
        r = R[k * len(H):(k + 1) * len(H)]; out[v] = r
        for F in fam:
            for i, q in zip(F, holm([r[i]['p'] for i in F])): r[i]['holm'] = float(q)
    for i, h in enumerate(H): print(*h); [print(f"   {v:9s} A ahead in {o[i]['groups_won']}, from {o[i]['min_margin']:.4f}, win {o[i]['win']:.4f}, corrected p {o[i]['holm']:.2g}") for v, o in out.items()]
    json.dump(out, open(f'results/precision_{mode}.json', 'w'), indent=1); print(f'{time.time() - t0:.0f}s')
