"""Weighted audits for any grouping of people. Survey weights throughout, households as the sampling unit."""
import os, sys, zipfile
import numpy as np, pandas as pd
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.isotonic import IsotonicRegression
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
import prepare as base
from zoo_2018 import enc

OCC = [500, 800, 1005, 1305, 1600, 2001, 2100, 2205, 2600, 3000, 3601, 3700, 4000, 4200, 4330, 4700, 5000, 6005, 6200, 7000, 7700, 9005, 9800]
def groupings(d):
    """every grouping as integer codes; occupation uses the major groups of the census code list"""
    f = lambda c, b: np.digitize(d[c].to_numpy(), b)
    return {'state': d.ST.to_numpy(), 'occupation': np.minimum(f('OCCP', OCC), 22), 'education': f('SCHL', [16, 18, 20, 21, 22, 23, 24]), 'age': f('AGEP', [25, 30, 35, 40, 45, 50, 55, 60, 65]),
            'employer': np.clip(d.COW.to_numpy(), 1, 7), 'hours': f('WKHP', [20, 30, 35, 40, 41, 50, 60]), 'marital': d.MAR.to_numpy(), 'sex-education': 10 * d.SEX.to_numpy() + f('SCHL', [16, 18, 20, 21, 22, 23])}
F = base.FEATURES
def model_list():
    sets = {'all': F}; sets.update({f'no-{c}': [x for x in F if x != c] for c in F}); s3 = ['AGEP', 'SCHL', 'WKHP']
    sets.update({'3': s3, '3+sex': s3 + ['SEX'], '3+occ': s3 + ['OCCP'], '3+mar': s3 + ['MAR'], '3+rel': s3 + ['RELP'], '3+cow': s3 + ['COW'], 'age-edu': ['AGEP', 'SCHL'], 'age-hours': ['AGEP', 'WKHP'], 'edu-hours': ['SCHL', 'WKHP'], 'occ-hours': ['OCCP', 'WKHP'], 'occ-edu': ['OCCP', 'SCHL'], 'occ-age': ['OCCP', 'AGEP'], 'occ-age-hours': ['OCCP', 'AGEP', 'WKHP'], 'occ-sex': ['OCCP', 'SEX'], 'edu-sex-rel': ['SCHL', 'SEX', 'RELP']})
    out = {f'boost:{k}': ('b', v) for k, v in sets.items()}; out.update({f'logit:{k}': ('l', sets[k]) for k in ('all', '3', '3+sex', '3+occ', '3+mar', 'age-hours', 'edu-hours', 'occ-hours', 'occ-edu', 'occ-age-hours')}); return out
def make(kind, cols):
    if kind == 'b': return HistGradientBoostingClassifier(random_state=base.SEED, max_iter=60)
    return make_pipeline(enc([c for c in cols if c in base.CATS], [c for c in cols if c in base.NUMS]), LogisticRegression(max_iter=300))
def raw_scores(name, d, y, tr, targets):
    k, cols = model_list()[name]; m = make(k, cols).fit(d[cols].iloc[tr], y[tr]); return [m.predict_proba(t[cols])[:, 1] for t in targets]
def iso(r, y, w): return IsotonicRegression(out_of_bounds='clip', y_min=.0005, y_max=.9995).fit(r, y, sample_weight=w)
def calibrate(rc, yc, wc, gc, rt, gt, local):
    """isotonic calibration with survey weights, on everybody or inside each group"""
    if not local: return iso(rc, yc, wc).predict(rt)
    out = np.empty(len(rt))
    for g in np.unique(gt): out[gt == g] = iso(rc[gc == g], yc[gc == g], wc[gc == g]).predict(rt[gt == g])
    return out

class Sample:
    """people with outcome y, group g (0..K-1), survey weight W and household h"""
    def __init__(self, y, g, W, h):
        self.y, self.g, self.W = y.astype(int), g, W.astype(float); self.K = g.max() + 1; self.tot = np.bincount(g, W); self.q = W / self.tot[g]; self.p = np.bincount(g, self.q * y); self.cell = np.unique(g.astype(np.int64) * (h.max() + 1) + h, return_inverse=True)[1]; self.hh = np.unique(h, return_inverse=True)[1]; self.nh = self.hh.max() + 1; self.share = self.tot / self.tot.sum()
    def cross(self, s):
        c = np.unique(s, return_inverse=True)[1]; L = c.max() + 1; f = lambda m: np.bincount(self.g[m] * L + c[m], self.q[m], self.K * L).reshape(self.K, L); pos, neg = f(self.y == 1), f(self.y == 0); return pos @ (np.cumsum(neg, 1) - neg / 2).T
    def influence(self, s, v):
        """AUROC of blend v and every person's contribution to its error (weighted, centred in each group)"""
        k = v[self.g] > 0; c = np.unique(s[k], return_inverse=True)[1]; y, g = self.y[k], self.g[k]; q = v[g] * self.q[k]; L = c.max() + 1; pos, neg = np.bincount(c, q * y, L), np.bincount(c, q * (1 - y), L); P, Q = pos.sum(), neg.sum(); below = np.cumsum(neg) - neg / 2; above = P - np.cumsum(pos) + pos / 2
        a = pos @ below / (P * Q); h = q * (np.where(y == 1, below[c], above[c]) - a * np.where(y == 1, Q, P)) / (P * Q); m = np.bincount(g, h, self.K); out = np.zeros(len(self.y)); out[k] = h - m[g] * self.q[k]; return a, out
    def se(self, h): s = np.bincount(self.hh, h, self.nh); return float(np.sqrt((s * s).sum()))
    def singles(self, s):
        """AUROC in every group and the contributions, group by group"""
        a = np.empty(self.K); h = np.zeros(len(self.y))
        for i in range(self.K): e = np.zeros(self.K); e[i] = 1; a[i], x = self.influence(s, e); h += x
        return a, h
    def se_groups(self, h):
        s = np.bincount(self.cell, h); gg = np.zeros(self.cell.max() + 1, int); gg[self.cell] = self.g; return np.sqrt(np.bincount(gg, s * s, self.K))

def household_ids(path, cache):
    if os.path.exists(cache): return np.load(cache)
    parts = []
    with zipfile.ZipFile(path) as z:
        for name in sorted(n for n in z.namelist() if n.lower().endswith('.csv')):
            with z.open(name) as f: d = pd.read_csv(f, usecols=['SERIALNO', 'AGEP', 'PINCP', 'WKHP', 'PWGTP'], dtype={'SERIALNO': str})
            parts.append(d.SERIALNO[(d.AGEP > 16) & (d.PINCP > 100) & (d.WKHP > 0) & (d.PWGTP >= 1)])
    h = pd.factorize(pd.concat(parts, ignore_index=True))[0]; np.save(cache, h); return h
