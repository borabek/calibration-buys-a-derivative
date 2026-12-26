"""Exploratory, not registered: where the hidden wins are, and threshold metrics on the confirmation part."""
import json, os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'checks'))
from audit_numbers import pair_best
FIPS = {1:'AL',2:'AK',4:'AZ',5:'AR',6:'CA',8:'CO',9:'CT',10:'DE',11:'DC',12:'FL',13:'GA',15:'HI',16:'ID',17:'IL',18:'IN',19:'IA',20:'KS',21:'KY',22:'LA',23:'ME',24:'MD',25:'MA',26:'MI',27:'MN',28:'MS',29:'MO',30:'MT',31:'NE',32:'NV',33:'NH',34:'NJ',35:'NM',36:'NY',37:'NC',38:'ND',39:'OH',40:'OK',41:'OR',42:'PA',44:'RI',45:'SC',46:'SD',47:'TN',48:'TX',49:'UT',50:'VT',51:'VA',53:'WA',54:'WV',55:'WI',56:'WY'}
for outcome in (50000, 200000):
    r = json.load(open(f'results/states_{outcome}_confirmation.json')); print(f'outcome > {outcome}')
    for v, q in r['versions'].items():
        h = np.array([o['best'] - o['best1'] for o in q['pairs']]); print(f'  {v}: win hidden from single states above 1e-3 in {(h > 1e-3).sum()} of 56 comparisons, above 1e-2 in {(h > 1e-2).sum()}, largest {h.max():.4f}')
        for i in np.argsort(-h)[:3]:
            o = q['pairs'][i]; w = np.array(o['w']); s = np.flatnonzero(w > 1e-6); print(f"     A={o['A']} B={o['B']}: best single {o['best1']:+.4f}, best blend {o['best']:+.4f} on", ', '.join(f"{FIPS[r['states'][j]]} {w[j]:.2f}" for j in s))
d = np.load('data/scores_50000.npz'); k = d['part'] == 3; y = d['y'][k]; st, g = np.unique(d['state'][k], return_inverse=True); n = np.bincount(g); names = sorted({f.split('|')[0] for f in d.files if '|' in f})
for v in ('global', 'local'):
    T = {m: (np.bincount(g, y * (d[f'{m}|{v}'][k] >= .5)) / n, np.bincount(g, d[f'{m}|{v}'][k] >= .5) / n) for m in names}; p = np.bincount(g, y) / n
    for name in ('precision', 'F1'):
        h = []
        for a in names:
            for b in names:
                if a == b: continue
                (ta, qa), (tb, qb) = T[a], T[b]; N = np.stack([tb, -ta]); D = np.stack([qb, qa])
                if name == 'F1': N, D = 2 * N, D + p
                s, two = pair_best(N, D); h.append((two - s, s, a, b))
        h.sort(reverse=True); f = np.array([x[0] for x in h]); print(f'  {name} at threshold 0.5, {v}: hidden from single states above 1e-3 in {(f > 1e-3).sum()} of 56, largest {f[0]:.4f} (A={h[0][2]}, B={h[0][3]}, best single {h[0][1]:+.4f}); pairs of states are exact by the audit number theorem')
