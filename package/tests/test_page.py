"""python package/tests/test_page.py: the page against the package on random tables. Needs node."""
import csv, json, os, subprocess, sys, tempfile
import numpy as np
from blendaudit import compare
HERE = os.path.dirname(os.path.abspath(__file__)); r = np.random.default_rng(11); worst = [0., 0., 0.]
with tempfile.TemporaryDirectory() as d:
    for t in range(40):
        K = int(r.integers(2, 13 if t < 35 else 45)); g = np.repeat(np.arange(K), r.integers(30, 80, K)); y = (r.random(len(g)) < (r.random(K) * .6 + .2)[g]).astype(int); f = float(r.choice([1.1, 1.5, 3]))
        for h in range(K): y[np.flatnonzero(g == h)[:2]] = [0, 1]
        S = {m: np.round(r.normal(size=len(g)) + y * r.random() + r.normal(size=K)[g] * .7, 1) for m in ('a', 'b', 'c')[:int(r.integers(2, 4))]}; path = os.path.join(d, 't.csv')
        with open(path, 'w', newline='') as o: w = csv.writer(o); w.writerow(['region', 'sick', *S]); w.writerows(zip([f'g{i:02d}' for i in g], y, *S.values()))
        J = json.loads(subprocess.run(['node', os.path.join(HERE, 'page_core.js'), path, str(f)], capture_output=True, text=True, check=True).stdout); R = compare(y, [f'g{i:02d}' for i in g], S, f, all_blends=False)
        for a, b in zip(J['runs'], R['runs']): assert a[:2] == [b['A'], b['B']]; worst = [max(x, abs(p - q)) for x, p, q in zip(worst, a[2:], (b['today'], b['near'], b['near_bound']))]
print('40 random tables: largest difference between page and package: today %.1e, largest win %.1e, bound %.1e' % tuple(worst)); assert worst[0] < 1e-12 and worst[1] < 1e-6 and worst[2] < 1e-4
