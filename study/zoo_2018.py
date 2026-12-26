"""Study S2/S3, development on 2018 only: more score versions, and the search for ranking reversals.

Everything here is exploratory. Models are fitted on the 2018 training part, calibrated on the 2018 calibration part
and scored on the 2018 discovery and confirmation parts together (40% of the people)."""
import sys, time
import numpy as np
from sklearn.compose import ColumnTransformer
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.isotonic import IsotonicRegression
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import OneHotEncoder, StandardScaler
from sklearn.tree import DecisionTreeClassifier
import prepare as base

SEED, CATS, NUMS = base.SEED, base.CATS, base.NUMS

def enc(cats, nums): return ColumnTransformer(([('c', OneHotEncoder(handle_unknown='ignore', min_frequency=20), cats)] if cats else []) + [('n', StandardScaler(), nums)])
def zoo():
    lr = lambda c, n: make_pipeline(enc(c, n), LogisticRegression(max_iter=300)); no = [c for c in CATS if c != 'POBP']
    z = dict(zip(base.NAMES, [(m, base.FEATURES) for m in base.models()]))
    z.update({'logistic-2': (lr([], ['SCHL', 'WKHP']), ['SCHL', 'WKHP']), 'logistic-3-state': (lr(['ST'], NUMS), NUMS + ['ST']), 'logistic-2-state': (lr(['ST'], ['SCHL', 'WKHP']), ['SCHL', 'WKHP', 'ST']),
              'logistic-state': (lr(CATS + ['ST'], NUMS), base.FEATURES + ['ST']), 'logistic-no-birthplace': (lr(no, NUMS), no + NUMS),
              'tree-4': (DecisionTreeClassifier(max_depth=4, random_state=SEED), base.FEATURES), 'boosting-3': (HistGradientBoostingClassifier(random_state=SEED), NUMS),
              'boosting-no-birthplace': (HistGradientBoostingClassifier(random_state=SEED), no + NUMS), 'boosting-no-job': (HistGradientBoostingClassifier(random_state=SEED), [f for f in base.FEATURES if f != 'OCCP'])})
    return z

def fit_scores(d, state, y, part, outcome, targets, names=None):
    """fit and calibrate on 2018; return scores on every target = (features, state) in the global and local version"""
    rng = np.random.default_rng(SEED + 1); tr = np.flatnonzero(part == 0); tr = rng.permutation(tr)[:200000]; ca = np.flatnonzero(part == 1); out = [dict() for _ in targets]
    for name, (m, cols) in zoo().items():
        if names and name not in names: continue
        t = time.time(); m.fit(d[cols].iloc[tr], y[tr]); f = lambda X: m.predict_proba(X[cols])[:, 1]; rc = f(d.iloc[ca])
        iso = IsotonicRegression(out_of_bounds='clip').fit(rc, y[ca]); g = lambda r: np.clip(iso.predict(r), .001, .999); gc = g(rc); z = lambda v: np.log(v / (1 - v))[:, None]
        lrs = {s: LogisticRegression(C=1e6, max_iter=1000).fit(z(gc[state[ca] == s]), y[ca][state[ca] == s]) for s in np.unique(state)}; assert min(l.coef_[0, 0] for l in lrs.values()) > 0
        for o, (X, st) in zip(out, targets):
            ge = g(f(X)); lo = np.empty_like(ge)
            for s in np.unique(st): j = st == s; lo[j] = lrs[s].predict_proba(z(ge[j]))[:, 1]
            o[name + '|global'], o[name + '|local'] = ge, lo
        print(f'  {name}: {time.time() - t:.0f}s', flush=True)
    return out

if __name__ == '__main__':
    t0 = time.time(); outcome = 50000; d = base.load(None, 'data/adults.pkl'); state = d.ST.to_numpy(); y = (d.PINCP > outcome).to_numpy().astype(int); part = base.split(state); ev = np.flatnonzero(part >= 2)
    o = fit_scores(d, state, y, part, outcome, [(d.iloc[ev], state[ev])])[0]
    old = np.load(f'data/scores_{outcome}.npz'); assert (old['y'] == y[ev]).all()
    print('largest change against the stored 2018 scores', max(abs(old[f] - o[f]).max() for f in old.files if '|' in f))
    np.savez_compressed('data/zoo_2018.npz', state=state[ev], y=y[ev], part=part[ev], **o); print(f'done in {time.time() - t0:.0f}s')
