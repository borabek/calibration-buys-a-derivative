"""Study S11 (study/prereg_health.md): do two states come close to the best blend of all of them, for models of health and not of income?
health_2024.py rehearse [n] models fitted, calibrated and compared on the health survey of 2023, on separate people; n is the number of the random split, 2023 if left out
health_2024.py run          the same models on the survey of 2024, once; refuses without study/prereg_health.lock
health_2024.py verdict FILE the predictions against stored results, without a new computation
Data: Behavioral Risk Factor Surveillance System, Centers for Disease Control and Prevention, files LLCP2023XPT.zip and LLCP2024XPT.zip in data/health.
Outcomes: told to have diabetes; own health called fair or poor. Eight models, each calibrated for the whole country (global) and inside each state (local). 4 x 56 = 224 comparisons. People count once each.
  loss       certified upper bound on the best win over all blends of the states, minus the exact win on the best pair of states
  triples    share of the triples of states on which some blend of three beats every blend of two of them
  criterion  bound on the extra win of any blend over the best pair from the private variation of the groups, without a search over blends"""
import io, itertools, json, os, sys, time, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
sys.path.insert(0, 'checks')
from blend_audit import audit, cross_matrix, pairs, pencil
NUMS = ['_AGE80', '_BMI5', 'EDUCA', 'INCOME3', 'CHILDREN']; CATS = ['SEXVAR', 'MARITAL', 'EMPLOY1', 'SMOKE100', 'EXERANY2', 'VETERAN3', 'RENTHOM1', 'MEDCOST1', 'CHECKUP1', 'PERSDOC3', 'ASTHMA3', 'HAVARTH4', 'DIFFWALK', 'CVDINFR4']
OUT = {'diabetes': ('DIABETE4', (1,), (2, 3, 4)), 'poor health': ('GENHLTH', (4, 5), (1, 2, 3))}
MODELS = ['logistic-3', 'logistic', 'naive-bayes', 'tree-6', 'tree-10', 'forest', 'boosting-3', 'boosting']; THREE = ['_AGE80', '_BMI5', 'SEXVAR']
TOL, KEEP, DROP, MOST, SHARE, SHOWN = 2e-4, 10, 56, 1e-3, .015, 170
def load(year):
    want = ['_STATE', *NUMS, *CATS, *(c for c, _, _ in OUT.values())]; parts = []
    with zipfile.ZipFile(f'data/health/LLCP{year}XPT.zip') as z:
        with z.open(z.namelist()[0]) as f: raw = io.BytesIO(f.read())
    for d in pd.read_sas(raw, format='xport', chunksize=60000): parts.append(d[want].astype('float32'))
    d = pd.concat(parts, ignore_index=True); d['EDUCA'] = d.EDUCA.where(d.EDUCA < 9); d['INCOME3'] = d.INCOME3.where(d.INCOME3 < 77); d['CHILDREN'] = d.CHILDREN.replace(88, 0).where(lambda c: c < 88); d['_BMI5'] /= 100
    for c in NUMS: d[c + '?'] = d[c].isna().astype('float32')
    return d
def fit(d, y, tr, ca, targets):
    """fit on tr, calibrate on ca, return the scores of every target in both versions"""
    from sklearn.compose import ColumnTransformer
    from sklearn.ensemble import HistGradientBoostingClassifier, RandomForestClassifier
    from sklearn.impute import SimpleImputer
    from sklearn.isotonic import IsotonicRegression
    from sklearn.linear_model import LogisticRegression
    from sklearn.naive_bayes import GaussianNB
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import OneHotEncoder, StandardScaler
    from sklearn.tree import DecisionTreeClassifier
    MISS = [c + '?' for c in NUMS]; num = make_pipeline(SimpleImputer(strategy='median'), StandardScaler()); full = ColumnTransformer([('n', num, NUMS), ('m', 'passthrough', MISS), ('c', OneHotEncoder(handle_unknown='ignore', sparse_output=False, dtype=np.float32), CATS)]); Z = full.fit(d[NUMS + MISS + CATS].iloc[tr].fillna({c: 0 for c in CATS})); small = make_pipeline(SimpleImputer(strategy='median'), StandardScaler()).fit(d[THREE].iloc[tr])
    f = lambda t: (small.transform(t[THREE]).astype('float32'), Z.transform(t[NUMS + MISS + CATS].fillna({c: 0 for c in CATS})).astype('float32')); T = [f(d.iloc[tr]), f(d.iloc[ca]), *(f(t) for t in targets)]; st = d['_STATE'].to_numpy()[ca]; out = [dict() for _ in targets]
    zoo = {'logistic-3': (0, LogisticRegression(max_iter=1000)), 'logistic': (1, LogisticRegression(max_iter=1000)), 'naive-bayes': (1, GaussianNB(var_smoothing=1e-3)), 'tree-6': (1, DecisionTreeClassifier(max_depth=6, random_state=0)), 'tree-10': (1, DecisionTreeClassifier(max_depth=10, min_samples_leaf=50, random_state=0)),
           'forest': (1, RandomForestClassifier(200, min_samples_leaf=20, n_jobs=4, random_state=0)), 'boosting-3': (0, HistGradientBoostingClassifier(random_state=0)), 'boosting': (1, HistGradientBoostingClassifier(random_state=0))}
    logit = lambda v: np.log(v / (1 - v))
    for n in MODELS:
        w, m = zoo[n]; m.fit(T[0][w], y[tr]); r = [m.predict_proba(t[w])[:, 1] for t in T[1:]]; iso = IsotonicRegression(out_of_bounds='clip').fit(r[0], y[ca]); g = [np.clip(iso.predict(x), .001, .999) for x in r]
        two = {s: LogisticRegression(C=1e6, max_iter=1000).fit(logit(g[0][st == s])[:, None], y[ca][st == s]) for s in np.unique(st)}
        for o, x, t in zip(out, g[1:], targets):                       # a state without calibration records keeps the calibration of the whole country
            q = t['_STATE'].to_numpy(); lo = x.copy()
            for s, l in two.items():
                if (q == s).any() and l.coef_[0, 0] > 0: lo[q == s] = l.predict_proba(logit(x[q == s])[:, None])[:, 1]
            o[f'{n}|global'], o[f'{n}|local'] = x, lo
    return out
def one(a):
    import private_variation as pv, triples as tr
    A, B, XA, XB, p = a; U, P = pencil(XA, XB, p); two = pairs(U, P)[0]; r = audit(U, P, 2e-5); d = np.diag(U) / np.diag(P); Q = tr.pair_best(U, P)
    tr.i, tr.j, tr.k = i, j, k = np.array(list(itertools.combinations(range(len(U)), 3))).T          # the test of triples.py for any number of groups
    t = np.maximum(np.maximum(Q[i, j], Q[i, k]), Q[j, k]); M = tr.margin(U, P, t + 1e-9)
    return dict(A=A, B=B, single=float(d.max()), pair=float(two), best=float(max(r['best'], two)), upper=float(max(r['upper'], two)), groups=int((r['w'] > 1e-4).sum()) if r['best'] > two + 1e-6 else 2, triples=float((M < 0).mean()), criterion=float(pv.bound(U, P)[1]))
def compare(d, tr, ca, target):
    states, g0 = np.unique(target['_STATE'].to_numpy(), return_inverse=True); K = len(states); out = dict(people=len(target), states=K, parts={})
    for tag, (c, yes, no) in OUT.items():
        z = d[c].to_numpy(); ok = np.isin(z, yes + no); y = np.isin(z, yes).astype(int); zt = target[c].to_numpy(); kt = np.isin(zt, yes + no); yt = np.isin(zt, yes).astype(int)[kt]; g = g0[kt]
        S = fit(d, y, tr[ok[tr]], ca[ok[ca]], [target[kt]])[0]; n = np.bincount(g, minlength=K); p = np.bincount(g, yt, K) / n; print(f'{tag}: {len(yt)} people, rate {yt.mean():.3f}, by state {p.min():.3f} to {p.max():.3f}, smallest state {n.min()}', flush=True)
        for v in ('global', 'local'):
            X = {m: cross_matrix(np.unique(S[f'{m}|{v}'], return_inverse=True)[1], yt, g, K) for m in MODELS}
            with Pool(5) as pool: R = pool.map(one, [(a, b, X[a], X[b], p) for a, b in itertools.permutations(MODELS, 2)], chunksize=1)
            out['parts'][f'{tag} {v}'] = R; l = np.array([r['upper'] - r['pair'] for r in R]); print(f"  {v:<7} loss above {TOL}: {(l > TOL).sum()} of {len(R)}, largest {l.max():.6f}; most groups used {max(r['groups'] for r in R)}; three beat two in {np.mean([r['triples'] for r in R]):.2%}; two beat one in {sum(r['pair'] > r['single'] + 1e-9 for r in R)}; criterion at most {TOL} in {sum(r['criterion'] <= TOL for r in R)}", flush=True)
    return out
def verdict(o):
    A = [r for R in o['parts'].values() for r in R]; l = np.array([r['upper'] - r['pair'] for r in A]); n = int((l > TOL).sum()); s = {k: float(np.mean([r['triples'] for r in R])) for k, R in o['parts'].items()}; c = sum(r['criterion'] <= TOL for r in A)
    V = [(f'a loss above {TOL} in at most {KEEP} of {len(A)}', n <= KEEP, n), (f'no loss above {MOST}', bool(l.max() <= MOST), float(l.max())), (f'three beat two in at most {SHARE:.1%} of the triples in every part', max(s.values()) <= SHARE, max(s.values())), (f'the criterion shows an extra win of at most {TOL} in at least {SHOWN} of {len(A)}', c >= SHOWN, c)]
    o['verdict'] = dict(predictions=[dict(text=t, holds=bool(h), value=x) for t, h, x in V], dropped=bool(n > DROP), triples=s)
    for i, (t, h, x) in enumerate(V, 1): print(f"prediction {i}, {t}: {x:.6g}, {'HOLDS' if h else 'FAILS'}", flush=True)
    if n > DROP: print('the claim is dropped')
if __name__ == '__main__':
    t0 = time.time(); mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == 'verdict': o = json.load(open(sys.argv[2])); verdict(o); sys.exit()
    if mode not in ('rehearse', 'run'): sys.exit(__doc__)
    name = 'results/health_2024.json' if mode == 'run' else 'results/health_rehearsal_2023.json'
    if mode == 'run': assert os.path.exists('study/prereg_health.lock'), 'the plan is not locked yet'; assert not os.path.exists(name), 'the locked run happens once'
    split = int(sys.argv[2]) if mode == 'rehearse' and len(sys.argv) > 2 else 2023
    if split != 2023: name = name.replace('.json', f'_{split}.json')
    d = load(2023); r = np.random.default_rng(split).random(len(d)); tr, ca = np.flatnonzero(r < .45), np.flatnonzero((r >= .45) & (r < .7)); print(f'2023: {len(d)} people, {d._STATE.nunique()} states and territories, read in {time.time() - t0:.0f} s', flush=True)
    target = d[r >= .7].reset_index(drop=True) if mode == 'rehearse' else load(2024); o = compare(d, tr, ca, target); verdict(o); json.dump(o, open(name, 'w'), indent=1); print(f'{time.time() - t0:.0f} s')
