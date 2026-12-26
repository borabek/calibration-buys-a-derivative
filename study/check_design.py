"""The seven predictions of prereg_design.md against the results of 2024, and the accepted bounds against the reported ones. Written after the run; it only reads."""
import json, re
from fractions import Fraction as F
R = json.load(open('results/design_2024.json')); text = {l.split(' | ')[0]: l for l in open('results/design_2024_lean.txt').read().split('\n') if ' | ' in l}; done = 0
for r in R:
    if r['file']: assert r['lean'] and abs(float(F(re.search(r'bound (\S+) ACCEPTED', text[r['file'].split('/')[-1]])[1])) - r['bound']) < 1e-12; done += 1
b = {(r['kind'], r['metric'], r['sets']): r['bound'] for r in R}; full = {(c['metric'], c['sets']): c['full'] for c in json.load(open('results/design_cover_2024.json')) if c['tau'] == 2000}
at_most = lambda metric, **t: all(b['main', metric, s.replace('_', ':')] <= v for s, v in t.items()); below = lambda kind, *k: all(b[(kind,) + x] is not None and b[(kind,) + x] < 0 for x in k)
five = [('auroc', 'regions'), ('auroc', 'divisions'), ('auroc', 'large:20000'), ('ap', 'regions'), ('ap', 'divisions')]
P = {1: at_most('auroc', regions=-.070, divisions=-.055, large_20000=-.040, large_10000=-.020), 2: at_most('ap', regions=-.085, divisions=-.055, large_30000=-.050), 3: below('main', ('ap', 'large:20000')),
     4: below('weights', *[k[1:] for k in b if k[0] == 'weights' and k[1:] != ('ap', 'large:20000')]), 5: below('joint', *five) and b['joint', 'auroc', 'large:10000'] is None and b['joint', 'ap', 'large:20000'] is None,
     6: all(.98 <= r['kept'] <= .99 if r['tau'] == 1000 else r['kept'] > .998 for r in R if 'kept' in r), 7: all(full[k] < 0 for k in five)}
print(done, 'accepted bounds equal the reported ones'); print('predictions that held:', [k for k, v in P.items() if v], 'failed:', [k for k, v in P.items() if not v])
