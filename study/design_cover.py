"""What the certified bounds say about people that the certified population leaves out: design_cover.py YEAR, after design_run.py.
AUROC: if the missing people add at most the share e to the positives and to the negatives of every group, the bound t becomes 1 - (1 - t) / (1 + e)^2 (Lean: design_covered).
Average precision: if they add at most the share e to the positives and negatives of mass at most h times the positives of every group, the bound becomes
t + 2 e + spill(e) + spill(h) with spill(x) = x log(1 + 1/x) (Lean: precision_covered).
Shown: the largest share e of missing people that keeps the bound below zero, for average precision with h = e * largest ratio of negatives to positives in a group; and the
bound for the full weights, from the largest shares of weight above the cut in any group. Those shares and the ratio are estimates from the sample, not certified numbers."""
import json, sys
import numpy as np
import robust_certificate as rc
spill = lambda x: x * np.log1p(1 / x)
def shifted(metric, t, e, h): return 1 - (1 - t) / (1 + e)**2 if metric == 'auroc' else t + 2 * e + spill(e) + spill(h)
if __name__ == '__main__':
    year = sys.argv[1]; d = np.load(f'data/robust_{year}.npz'); hh = np.unique(d['hh'], return_inverse=True)[1]; w = d['w'].astype(float); total = np.bincount(hh, w); neg = d['z'] >= rc.R; out = []
    for r in json.load(open(f'results/design_{year}.json')):
        if r['kind'] not in ('main', 'cut') or r['bound'] is None or r['bound'] >= 0: continue
        look, K = rc.groups_of(r['sets']); g = look[d['st']]; c = w * np.minimum(1, r['tau'] / total[hh]); mass = lambda v, q: np.bincount(g[(g >= 0) & q], v[(g >= 0) & q], K); P, N, dP, dN = mass(c, ~neg), mass(c, neg), mass(w - c, ~neg), mass(w - c, neg); m, t = r['metric'], r['bound']; ratio = (N / P).max(); lo, hi = 1e-9, 1.
        e, h = ((dP / P).max(), (dN / P).max()) if m == 'ap' else (max((dP / P).max(), (dN / N).max()),) * 2
        for _ in range(60): mid = (lo + hi) / 2; lo, hi = (mid, hi) if shifted(m, t, mid, mid * ratio) < 0 else (lo, mid)
        out.append(dict(metric=m, sets=r['sets'], tau=r['tau'], bound=t, largest=round(lo, 5), above=[round(float(e), 5), round(float(h), 5)], full=round(float(shifted(m, t, e, h)), 4))); print(f"cut at {r['tau']}, {m:<5} {r['sets']:<11} bound {t:+.3f}: below zero up to a missing share of {lo:.4f}; weight above the cut {e:.4f}, {h:.4f}; bound for the full weights {out[-1]['full']:+.4f}")
    json.dump(out, open(f'results/design_cover_{year}.json', 'w'), indent=1)
