"""Data for robust_certificate.py: household, kind, weight, state and cell (year, state and PUMA, the smallest area in the public file)
of every working adult.
robust_data.py 2019            also compares the scores with the stored ones of 2019, to test the code for the later years
robust_data.py 2022 2023       two later years, scored by the same models of 2018; the income threshold moves with the consumer price index
Kind = 12 * level of boosting + level of Naive Bayes, plus 144 if the outcome is negative; the edges of the levels come from 2018."""
import sys, time, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
import prepare as base
from study_2019 import RELSHIPP
from study_states import PATH, CUT
Q = 12; R = Q * Q; MODELS = ('boosting', 'naive-bayes')
def part_file(a):
    path, name, year = a; cols = [c for c in base.FEATURES if c != 'RELP'] + ['RELSHIPP', 'PINCP', 'PWGTP', 'SERIALNO', 'PUMA']
    with zipfile.ZipFile(path) as z:
        with z.open(name) as f: st = 'ST' if 'ST' in pd.read_csv(f, nrows=0).columns else 'STATE'
        out = []
        with z.open(name) as f:
            for d in pd.read_csv(f, usecols=cols + [st], chunksize=300000, dtype={'SERIALNO': str}):
                d = d[(d.AGEP > 16) & (d.PINCP > 100) & (d.WKHP > 0) & (d.PWGTP >= 1)].rename(columns={st: 'ST'}); d['RELP'] = d.pop('RELSHIPP').map(RELSHIPP); assert d.RELP.notna().all(); s = str(year) + d.pop('SERIALNO'); d = d.fillna(-1).astype(np.int32); d['home'] = s; d['year'] = year; out.append(d)
    return pd.concat(out, ignore_index=True)
def raw(years):
    names = [(PATH[y], n, y) for y in years for n in sorted(n for n in zipfile.ZipFile(PATH[y]).namelist() if n.lower().endswith('.csv'))]
    with Pool(4) as pool: d = pd.concat(pool.map(part_file, names, chunksize=1), ignore_index=True)
    return d
def score(T):
    from zoo_2018 import fit_scores
    d = base.load(None, 'data/adults.pkl'); st = d.ST.to_numpy(); return fit_scores(d, st, (d.PINCP > 50000).to_numpy().astype(int), base.split(st), 50000, [(T, T.ST.to_numpy())], list(MODELS))[0]
def levels(new):
    old = np.load('data/scores_50000.npz'); return [np.searchsorted(np.unique(np.quantile(old[m + '|global'][old['part'] == 2], np.linspace(0, 1, Q + 1)[1:-1])), new[m + '|global'], side='right') for m in MODELS]
def save(tag, hh, a, b, y, w, st, cell): np.savez_compressed(f'data/robust_{tag}.npz', hh=hh, z=(a * Q + b + R * (1 - y)).astype(np.int32), w=w.astype(np.int32), st=st.astype(np.int16), cell=cell.astype(np.int32)); print(tag, len(hh), 'adults,', len(np.unique(hh)), 'households,', len(np.unique(cell)), 'cells', flush=True)
if __name__ == '__main__':
    t0 = time.time(); years = [int(x) for x in sys.argv[1:]]; T = raw(years); hh = pd.factorize(T.home)[0]; o = score(T); l = levels(o); y = (T.PINCP.to_numpy() > np.array([CUT[k] for k in T.year])).astype(int); w, st = T.PWGTP.to_numpy(), T.ST.to_numpy(); cell = pd.factorize(T.year.astype(np.int64) * 10**8 + T.ST.astype(np.int64) * 10**6 + T.PUMA)[0]
    if years == [2019]: old = np.load('data/s2_2019_50000.npz'); assert (st == old['state']).all() and (y == old['y']).all() and all((a == b).all() for a, b in zip(l, levels(old))); print('levels and outcomes equal the stored ones')
    save('_'.join(map(str, years)), hh, *l, y, w, st, cell)
    if len(years) > 1:
        for k in years: q = (T.year == k).to_numpy(); save(str(k), hh[q], l[0][q], l[1][q], y[q], w[q], st[q], cell[q])
    print(f'{time.time() - t0:.0f}s')
