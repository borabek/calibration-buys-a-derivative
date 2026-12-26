"""Writes tool/example.csv: made-up people in 8 regions. A separates people inside a region a little better, B knows the level of the region."""
import csv, os
import numpy as np
rng = np.random.default_rng(3); names = ['North', 'East', 'South', 'West', 'Hills', 'Coast', 'Lakes', 'Plain']; rows = []
for i, m in enumerate(names):
    for _ in range(500): y = int(rng.random() < .15 + .05 * i); rows.append((m, y, round(1.0 * y + rng.normal(), 3), round(.75 * y + .12 * i + rng.normal(), 3)))
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'example.csv'), 'w', newline='') as f: w = csv.writer(f, lineterminator='\n'); w.writerow(['region', 'sick', 'score_a', 'score_b']); w.writerows(rows)
