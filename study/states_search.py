"""Development for study S3c, on 2018 and 2019 only: which reversals between states would two more survey years settle?
Every pair of score versions already computed, every pair of states together as they are, survey weights, households as the unit."""
import itertools, json
import numpy as np, pandas as pd
from multiprocessing import Pool
import prepare as base
from groups_lib import *
from study_2019 import load_2019
D18 = base.load(None, 'data/adults.pkl'); PART = base.split(D18.ST.to_numpy()); Y18 = (D18.PINCP > 50000).to_numpy().astype(int); W18 = D18.PWGTP.to_numpy().astype(float); G18 = np.unique(D18.ST, return_inverse=True)[1]
def scores(a):
    """calibrated on part 1 of 2018; evaluated on parts 2 and 3 of 2018 and on all of 2019"""
    n, v, year = a; R = np.load(f'data/pop_raw_{year}.npz'); c = PART == 1; g = G18[PART >= 1] if year == 2018 else np.unique(load_2019().ST, return_inverse=True)[1]
    s = calibrate(R[n + '|c'], Y18[c], W18[c], G18[c], R[n + '|t'], g, v == 'local'); return s[PART[PART >= 1] >= 2] if year == 2018 else s
def sample(year):
    if year == 2018: k = PART >= 2; return Sample(Y18[k], G18[k], W18[k], np.load('data/households_2018.npy')[k])
    d = load_2019(); return Sample((d.PINCP > 50000).to_numpy().astype(int), np.unique(d.ST, return_inverse=True)[1], d.PWGTP.to_numpy().astype(float), pd.read_pickle('data/households_2019.pkl').hh.to_numpy())
def one(a):
    s = scores(a); S = sample(a[2]); return S.cross(s)
if __name__ == '__main__':
    names = sorted({k.split('|')[0] for k in np.load('data/pop_raw_2019.npz')}); V = [(n, v) for n in names for v in ('global', 'local')]; years = (2018, 2019)
    with Pool(4) as pool: C = pool.map(one, [(n, v, y) for y in years for n, v in V], chunksize=1)
    C = {(n, v, y): c for (y, (n, v)), c in zip(itertools.product(years, V), C)}; S = {y: sample(y) for y in years}; K = 51; out = []
    I, J = np.triu_indices(K, 1)
    for a, b in itertools.permutations(V, 2):
        win = []; lead = []
        for y in years:
            D = C[(*b, y)] - C[(*a, y)]; p, w = S[y].p, S[y].share; lead.append((-np.diag(D) / (p * (1 - p))).min()); u, v = w[I] / (w[I] + w[J]), w[J] / (w[I] + w[J]); q = u * p[I] + v * p[J]
            win.append((u * u * D[I, I] + v * v * D[J, J] + u * v * (D[I, J] + D[J, I])) / (q * (1 - q)))
        if min(lead) <= 0: continue
        for k in np.flatnonzero((win[0] > 0) & (win[1] > 0)): out.append(dict(A=a, B=b, i=int(I[k]), j=int(J[k]), lead=[float(x) for x in lead], win=[float(x[k]) for x in win]))
    print(len(V), 'versions,', len(out), 'candidates with A ahead in 51 states in both years and B ahead on the union in both', flush=True)
    json.dump(out, open('results/states_search.json', 'w'))
