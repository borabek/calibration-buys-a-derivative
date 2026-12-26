"""Study S9 (draft, study/hospitals_plan.md): how many hospitals must an audit of mortality models blend?
hospitals.py dry            writes made-up tables in the format of the database to a temporary folder and runs the whole analysis on them
hospitals.py rehearse       the audit part on small groups cut out of the 2018 income survey (needs data/scores_200000.npz)
hospitals.py run FOLDER     the registered run, once; FOLDER holds the tables patient, hospital, apacheApsVar and apachePatientResult as .csv.gz
The script reads no real hospital record before study/hospitals_plan.lock exists.

People: adults, one stay per patient, with a published risk and a known outcome. Hospitals: at least LEAST deaths and LEAST survivors in each half of the test part.
Six models, each calibrated for all hospitals together and with a shrunken shift per hospital. 30 ordered pairs of models x 2 = 60 comparisons.
The same is done with larger groups: region of the country x number of beds. For each comparison
  loss     certified upper bound on the best win over all blends, minus the exact win on the best pair of hospitals
  carried  the best pair and the best blend are chosen on one half of the test part and compared on the other, both ways, and averaged: what a blend of many hospitals gains on new patients
  kept     the win of the best blend on the half on which it was not chosen, over its win on the half on which it was chosen, as a ratio of means"""
import glob, hashlib, itertools, json, os, sys, tempfile, time
from multiprocessing import Pool
import numpy as np
import pandas as pd
from blend_audit import audit, cross_matrix, pairs, pencil, value
APS = ['intubated', 'vent', 'dialysis', 'eyes', 'motor', 'verbal', 'urine', 'wbc', 'temperature', 'respiratoryrate', 'sodium', 'heartrate', 'meanbp', 'ph', 'hematocrit', 'creatinine', 'albumin', 'pao2', 'pco2', 'bun', 'glucose', 'bilirubin', 'fio2']
MODELS = ['published', 'age-score', 'logistic', 'naive-bayes', 'forest', 'boosting']; LEAST = 10; TOL = 1e-3
def u(ids, salt): return np.array([int(hashlib.sha256(f'{salt}:{i}'.encode()).hexdigest()[:13], 16) / 16 ** 13 for i in ids])
def tables(folder):
    def get(name, cols):
        p = [f for f in glob.glob(os.path.join(folder, '*')) if os.path.basename(f).lower() in (name.lower() + '.csv', name.lower() + '.csv.gz')]; assert len(p) == 1, f'{name} not found'
        return pd.read_csv(p[0], usecols=lambda c: c.lower() in cols).rename(columns=str.lower)
    a = get('patient', {'patientunitstayid', 'uniquepid', 'hospitalid', 'age', 'gender', 'hospitaldischargestatus', 'unitvisitnumber'}); b = get('apacheApsVar', {'patientunitstayid', *APS}); c = get('apachePatientResult', {'patientunitstayid', 'apacheversion', 'acutephysiologyscore', 'predictedhospitalmortality'})
    q = get('hospital', {'hospitalid', 'numbedscategory', 'region'}).fillna('unknown'); a = a.merge(pd.DataFrame(dict(hospitalid=q.hospitalid, stratum=q.region.astype(str) + ' | ' + q.numbedscategory.astype(str))), on='hospitalid', how='left'); a['stratum'] = a.stratum.fillna('unknown'); flow = [('stays', len(a))]; a['age'] = pd.to_numeric(a.age.astype(str).str.replace('> 89', '90', regex=False), errors='coerce'); a = a[(a.age >= 18) & (a.unitvisitnumber == 1)]; flow.append(('adults, first unit stay of a hospital stay', len(a)))
    a = a[a.hospitaldischargestatus.isin(['Alive', 'Expired'])]; flow.append(('known outcome', len(a))); c = c[c.apacheversion == 'IVa'].drop(columns='apacheversion').drop_duplicates('patientunitstayid'); c['published'] = pd.to_numeric(c.predictedhospitalmortality, errors='coerce'); c = c[c.published.between(0, 1) & (c.acutephysiologyscore >= 0)]
    a = a.merge(c, on='patientunitstayid').merge(b.drop_duplicates('patientunitstayid'), on='patientunitstayid'); flow.append(('published risk and measurements', len(a))); a['r'] = u(a.patientunitstayid, 'stay'); a = a.sort_values('r').drop_duplicates('uniquepid').reset_index(drop=True); flow.append(('one stay per patient', len(a)))
    X = a[APS].apply(pd.to_numeric, errors='coerce').where(lambda t: t >= 0); return a, X, (a.hospitaldischargestatus == 'Expired').to_numpy().astype(int), a.hospitalid.to_numpy(), flow
def fit(a, X, y, h):
    """raw scores of the six models, fitted on 40% of the patients, and calibration on another 20%"""
    from sklearn.ensemble import HistGradientBoostingClassifier, RandomForestClassifier
    from sklearn.isotonic import IsotonicRegression
    from sklearn.linear_model import LogisticRegression
    from sklearn.naive_bayes import GaussianNB
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import StandardScaler
    r = u(a.uniquepid, 'split'); tr, ca = r < .4, (r >= .4) & (r < .6); half = np.where(r < .6, 0, np.where(r < .8, 1, 2)); med = X[tr].median().fillna(0); Z = np.c_[X.fillna(med), X.isna(), a.age, (a.gender == 'Male')].astype(float); lo, hi = np.quantile(Z[tr], [.01, .99], axis=0); Z = np.clip(Z, lo, hi); E = np.c_[a.age, a.acutephysiologyscore].astype(float); raw = {'published': a.published.to_numpy()}
    for name, m, D in (('age-score', make_pipeline(StandardScaler(), LogisticRegression(max_iter=2000)), E), ('logistic', make_pipeline(StandardScaler(), LogisticRegression(max_iter=2000)), Z), ('naive-bayes', GaussianNB(var_smoothing=1e-3), Z),
                       ('forest', RandomForestClassifier(300, min_samples_leaf=20, n_jobs=4, random_state=0), Z), ('boosting', HistGradientBoostingClassifier(learning_rate=.05, max_iter=200, min_samples_leaf=50, random_state=0), Z)): raw[name] = m.fit(D[tr], y[tr]).predict_proba(D)[:, 1]
    out = {}
    for name, s in raw.items():
        g = np.clip(IsotonicRegression(out_of_bounds='clip').fit(s[ca], y[ca]).predict(s), .002, .998); out[f'{name}|global'] = g; f = np.log(g / (1 - g)); shift = {}
        for q in np.unique(h):                                         # one logistic shift per hospital with a normal prior of variance 1/4
            k = ca & (h == q); d = 0.
            for _ in range(30): p = 1 / (1 + np.exp(-f[k] - d)); d += np.clip(((y[k] - p).sum() - 4 * d) / ((p * (1 - p)).sum() + 4), -1, 1)
            shift[q] = d
        out[f'{name}|local'] = 1 / (1 + np.exp(-f - np.array([shift[q] for q in h])))
    return out, half
def one(j):
    A, B, v, (X, Y1, Y2) = j; t = time.time(); r = {}
    for tag, (XA, XB, p) in (('all', X), ('1', Y1), ('2', Y2)):
        U, P = pencil(XA, XB, p); two, w2 = pairs(U, P); a = audit(U, P, 2e-5 if tag == 'all' else 1e-3); w, best = (a['w'], a['best']) if a['best'] > two else (w2, two); r[tag] = (U, P, w2, w); d = np.diag(U) / np.diag(P)
        if tag == 'all': o = dict(A=A, B=B, version=v, single=float(d.max()), pair=float(two), best=float(best), upper=float(max(a['upper'], two)), groups=int((w > 1e-3).sum()))
    c = [(value(r[t][0], r[t][1], r[s][3]) - value(r[t][0], r[t][1], r[s][2]), value(r[t][0], r[t][1], r[s][3]), value(r[s][0], r[s][1], r[s][3])) for s, t in (('1', '2'), ('2', '1'))]; return o | dict(carried=float(np.mean([x[0] for x in c])), win_new=float(np.mean([x[1] for x in c])), win_old=float(np.mean([x[2] for x in c])), sec=time.time() - t)
def study(S, y, h, half, models, versions=('global', 'local')):
    ok = [q for q in np.unique(h) if all(min(y[(h == q) & (half == t)].sum(), (1 - y[(h == q) & (half == t)]).sum()) >= LEAST for t in (1, 2))]; k = np.isin(h, ok) & (half > 0); g = np.searchsorted(ok, h[k]); K = len(ok); yy, hh = y[k], half[k]; assert K >= 3, 'fewer than three hospitals are large enough'; jobs = []; M = {}
    for t in (0, 1, 2):
        m = hh > 0 if t == 0 else hh == t; M[t] = np.bincount(g[m], yy[m], K) / np.bincount(g[m], minlength=K)
        for n in models:
            for v in versions: M[t, n, v] = cross_matrix(np.unique(S[f'{n}|{v}'][k][m], return_inverse=True)[1], yy[m], g[m], K)
    for v in versions:
        for a, b in itertools.permutations(models, 2): jobs.append((a, b, v, [(M[t, a, v], M[t, b, v], M[t]) for t in (0, 1, 2)]))
    with Pool(5) as pool: R = pool.map(one, jobs, chunksize=2)
    return dict(hospitals=K, patients=int(k.sum()), deaths=int(yy.sum()), comparisons=R)
def report(o):
    R = o['comparisons']; l = np.array([r['upper'] - r['pair'] for r in R]); c = np.array([r['carried'] for r in R]); gap = max(r['upper'] - r['best'] for r in R); s = dict(above=float((l > TOL).mean()), median_loss=float(np.median(l)), largest_loss=float(l.max()), carried=float(c.mean()), carried_most=float(c.max()), carried_above=float((c > TOL).mean()), gap=float(gap), kept=float(sum(r['win_new'] for r in R) / sum(r['win_old'] for r in R)), two_beat_one=float(np.mean([r['pair'] > r['single'] + 1e-9 for r in R])), groups=float(np.median([r['groups'] for r in R]))); o['summary'] = s
    print(f"{o['hospitals']} groups, {o['patients']} people, {o['deaths']} events, {len(R)} comparisons\n  loss of the best pair: median {s['median_loss']:.5f}, largest {s['largest_loss']:.5f}, above {TOL} in {s['above']:.0%}; best blend uses {s['groups']:.0f} groups in the median\n  carried to the other half: mean {s['carried']:+.5f}, largest {s['carried_most']:+.5f}, above {TOL} in {s['carried_above']:.0%}; share of the win that is kept {s['kept']:+.2f}\n  certified bound minus best blend at most {gap:.1e}; slowest comparison {max(r['sec'] for r in R):.1f} s", flush=True); return o
def fake(folder, n=200000, H=208):
    rng = np.random.default_rng(0); size = rng.lognormal(0, .8, H); h = rng.choice(H, n, p=size / size.sum()); sev = rng.normal(size=n) + rng.normal(0, .3, H)[h]; y = rng.random(n) < 1 / (1 + np.exp(3.1 - 1.2 * sev)); i = np.arange(n) + 10 ** 6; age = np.clip(rng.normal(63, 16, n), 15, 95).astype(int)
    pd.DataFrame(dict(patientunitstayid=i, uniquepid=[f'p{x // 1.2:.0f}' for x in i], hospitalid=h + 50, age=['> 89' if a > 89 else str(a) for a in age], gender=np.where(rng.random(n) < .54, 'Male', 'Female'), hospitaldischargestatus=np.where(rng.random(n) < .01, None, np.where(y, 'Expired', 'Alive')), unitvisitnumber=1 + (rng.random(n) < .15))).to_csv(f'{folder}/patient.csv.gz', index=False)
    pd.DataFrame(dict(hospitalid=np.arange(H) + 50, numbedscategory=rng.choice(['<100', '100 - 249', '250 - 499', '>= 500', None], H), region=rng.choice(['Midwest', 'South', 'West', 'Northeast', None], H, p=[.3, .3, .2, .1, .1]))).to_csv(f'{folder}/hospital.csv.gz', index=False)
    T = {c: np.where(rng.random(n) < .25, -1, np.round(50 + 10 * (sev * w + rng.normal(size=n)), 1)) for c, w in zip(APS, rng.uniform(-.5, .8, len(APS)))}; pd.DataFrame(dict(patientunitstayid=i, **T)).to_csv(f'{folder}/apacheApsVar.csv.gz', index=False)
    p = 1 / (1 + np.exp(3.1 - 1.1 * sev - .5 * rng.normal(size=n))); pd.concat([pd.DataFrame(dict(patientunitstayid=i, apacheversion=v, acutephysiologyscore=np.maximum(0, 45 + 20 * sev + 8 * rng.normal(size=n)).astype(int), predictedhospitalmortality=np.where(rng.random(n) < .05, -1, p))) for v in ('IV', 'IVa')]).to_csv(f'{folder}/apachePatientResult.csv.gz', index=False)
def full(folder):
    a, X, y, h, flow = tables(folder); print('; '.join(f'{k}: {v}' for k, v in flow), flush=True); S, half = fit(a, X, y, h); print('hospitals'); o = dict(flow=flow, hospitals=report(study(S, y, h, half, MODELS))); print('region x beds'); o['strata'] = report(study(S, y, a.stratum.to_numpy(), half, MODELS)); return o
if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else ''; t0 = time.time()
    if mode == 'dry':
        with tempfile.TemporaryDirectory() as d: fake(d); full(d)
    elif mode == 'rehearse':
        d = np.load('data/scores_200000.npz'); k = d['part'] == 3; st, y = d['state'][k], d['y'][k].astype(int); names = ['logistic', 'logistic-3', 'naive-bayes', 'tree-6', 'forest', 'boosting']; S = {f'{m}|{v}': d[f'{m}|{v}'][k] for m in names for v in ('global', 'local')}; res = []
        for seed in range(3):
            rng = np.random.default_rng(seed); h = np.full(len(y), -1); half = np.zeros(len(y), int); q = 0
            for s in np.unique(st):                                    # up to two groups of 150 to 1200 people out of every state
                i = rng.permutation(np.flatnonzero(st == s)); at = 0
                for size in rng.integers(150, 1200, 2):
                    if at + size <= len(i): j = i[at:at + size]; h[j] = q; half[j] = 1 + np.arange(size) % 2; q += 1; at += size
            res.append(report(study(S, y, h, half, names)))
        json.dump(res, open('results/hospitals_rehearsal.json', 'w'), indent=1)
    elif mode == 'run':
        assert os.path.exists('study/hospitals_plan.lock'), 'the plan is not locked yet'; assert not os.path.exists('results/hospitals.json'), 'the registered run happens once'; json.dump(full(sys.argv[2]), open('results/hospitals.json', 'w'), indent=1)
    else: sys.exit(__doc__)
    print(f'{time.time() - t0:.0f} s')
