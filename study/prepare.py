"""Study E2, step 1: read the census file, make the splits, train the eight models, calibrate, save scores."""
import os, sys, time, zipfile
import numpy as np, pandas as pd
from sklearn.compose import ColumnTransformer
from sklearn.ensemble import ExtraTreesClassifier, HistGradientBoostingClassifier, RandomForestClassifier
from sklearn.isotonic import IsotonicRegression
from sklearn.linear_model import LogisticRegression
from sklearn.naive_bayes import GaussianNB
from sklearn.neural_network import MLPClassifier
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import OneHotEncoder, StandardScaler
from sklearn.tree import DecisionTreeClassifier

SEED = 20261223
FEATURES = ['AGEP', 'COW', 'SCHL', 'MAR', 'OCCP', 'POBP', 'RELP', 'WKHP', 'SEX', 'RAC1P']
CATS = ['COW', 'MAR', 'OCCP', 'POBP', 'RELP', 'SEX', 'RAC1P']; NUMS = ['AGEP', 'SCHL', 'WKHP']
NAMES = ['logistic', 'logistic-3', 'naive-bayes', 'tree-6', 'forest', 'extra-trees', 'boosting', 'neural-net']

def load(path, cache):
    if os.path.exists(cache): return pd.read_pickle(cache)
    parts = []
    with zipfile.ZipFile(path) as z:
        for name in sorted(n for n in z.namelist() if n.lower().endswith('.csv')):
            with z.open(name) as f:
                d = pd.read_csv(f, usecols=FEATURES + ['ST', 'PINCP', 'PWGTP'])
            parts.append(d[(d.AGEP > 16) & (d.PINCP > 100) & (d.WKHP > 0) & (d.PWGTP >= 1)].fillna(-1).astype(np.int32))
    d = pd.concat(parts, ignore_index=True); d.to_pickle(cache); return d

def split(state):
    """0 train, 1 calibration, 2 discovery, 3 confirmation; random inside each state"""
    rng = np.random.default_rng(SEED); part = np.empty(len(state), np.int8)
    for s in np.unique(state):
        i = rng.permutation(np.flatnonzero(state == s)); c = np.round(len(i) * np.array([.30, .60, .75])).astype(int)
        for k, block in enumerate(np.split(i, c)): part[block] = k
    return part

def models():
    enc = lambda: ColumnTransformer([('c', OneHotEncoder(handle_unknown='ignore', min_frequency=20), CATS), ('n', StandardScaler(), NUMS)])
    return [make_pipeline(enc(), LogisticRegression(max_iter=300)),
            make_pipeline(ColumnTransformer([('n', StandardScaler(), NUMS)]), LogisticRegression()),
            GaussianNB(), DecisionTreeClassifier(max_depth=6, random_state=SEED),
            RandomForestClassifier(200, min_samples_leaf=5, n_jobs=4, random_state=SEED),
            ExtraTreesClassifier(200, min_samples_leaf=5, n_jobs=4, random_state=SEED),
            HistGradientBoostingClassifier(random_state=SEED),
            make_pipeline(enc(), MLPClassifier((32,), early_stopping=True, max_iter=30, random_state=SEED))]

if __name__ == '__main__':
    outcome = int(sys.argv[1]); t0 = time.time()
    d = load('data/acs_pums_2018/csv_pus.zip', 'data/adults.pkl'); state = d.ST.to_numpy(); y = (d.PINCP > outcome).to_numpy().astype(int); part = split(state)
    print(f'{len(d)} adults, {len(np.unique(state))} states, outcome > {outcome}: prevalence {y.mean():.3f}, by state {min(y[state == s].mean() for s in np.unique(state)):.3f} to {max(y[state == s].mean() for s in np.unique(state)):.3f}', f'{time.time() - t0:.0f}s', flush=True)
    rng = np.random.default_rng(SEED + 1); tr = np.flatnonzero(part == 0); tr = rng.permutation(tr)[:200000]; ca = np.flatnonzero(part == 1); ev = np.flatnonzero(part >= 2); X = d[FEATURES]
    out = {}
    for name, m in zip(NAMES, models()):
        t = time.time(); m.fit(X.iloc[tr], y[tr]); f = lambda i: m.predict_proba(X.iloc[i])[:, 1]; rc, re = f(ca), f(ev)
        iso = IsotonicRegression(out_of_bounds='clip').fit(rc, y[ca]); g = lambda r: np.clip(iso.predict(r), .001, .999); gc, ge = g(rc), g(re); lo = np.empty_like(ge)
        for s in np.unique(state):
            i, j = state[ca] == s, state[ev] == s; z = lambda v: np.log(v / (1 - v))[:, None]
            lr = LogisticRegression(C=1e6, max_iter=1000).fit(z(gc[i]), y[ca][i]); assert lr.coef_[0, 0] > 0; lo[j] = lr.predict_proba(z(ge[j]))[:, 1]
        out[name + '|global'], out[name + '|local'] = ge, lo; print(f'  {name}: {time.time() - t:.0f}s', flush=True)
    np.savez_compressed(f'data/scores_{outcome}.npz', state=state[ev], y=y[ev], part=part[ev], **out); print(f'done in {time.time() - t0:.0f}s')
