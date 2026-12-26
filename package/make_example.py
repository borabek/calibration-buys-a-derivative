"""python package/make_example.py: writes the made-up example. one of the leads on the file depends on the mix of regions."""
import csv, os
import numpy as np
r = np.random.default_rng(3); names = ['Coast', 'Hills', 'Lakes', 'North', 'Plain', 'South', 'Valley', 'West']; shift = np.linspace(-1.2, 1.2, 8)[r.permutation(8)]
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'src', 'blendaudit', 'example.csv'), 'w', newline='') as f:
    out = csv.writer(f); out.writerow(['region', 'sick', 'score_a', 'score_b', 'score_c'])
    for g, m in enumerate(names):
        for _ in range(int(r.integers(120, 400))): y = int(r.random() < .2 + .06 * g); z = r.normal(); out.writerow([m, y, *(f'{v:.3f}' for v in (.8 * y + z, 1.02 * y + .4 * shift[g] + r.normal(), .9 * y - .5 * shift[g] * (g % 2) + r.normal()))])
