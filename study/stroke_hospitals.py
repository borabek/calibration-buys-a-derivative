"""Study S10 (study/prereg_stroke.md): how many hospitals must an audit of models for stroke patients blend?
stroke_hospitals.py dry         a made-up table in the format of the published file, the whole analysis
stroke_hospitals.py rehearse    the audit part on small groups cut out of the 2018 income survey (needs data/scores_50000.npz)
stroke_hospitals.py run         the real file data/stroke/ist.csv, once; refuses without study/prereg_stroke.lock
stroke_hospitals.py verdict     the predictions against the stored results, without a new computation
Data: International Stroke Trial, 19,435 patients in 467 hospitals of 36 countries, published by Sandercock, Niewada and Czlonkowska in Trials 12 (2011) 101, additional file 1, licence CC BY.
Outcomes six months after the stroke: dead; dead or dependent. Seven models, each calibrated for all patients (global) and with a shrunken shift per hospital (local). Ordered pairs of models: 42 x 2 versions = 84 comparisons for each outcome and grouping.
Every patient is scored by models that were fitted and calibrated on other patients (five folds). Groups: hospitals, and countries, with at least LEAST events and LEAST others in each random half. For each comparison
  loss       certified upper bound on the best win over all blends, minus the exact win on the best pair of groups
  carried    the best pair and the best blend are chosen on one half and compared on the other, both ways, and averaged
  kept       mean win of the best blend on the half on which it was not chosen, over its mean win on the half on which it was chosen
  criterion  bound on the extra win of any blend over the best pair from the private variation of the groups"""
import itertools, json, os, sys, tempfile, time
from multiprocessing import Pool
import numpy as np, pandas as pd
sys.path.insert(0, 'checks')
from blend_audit import audit, cross_matrix, pairs, pencil, value
YN = ['RSLEEP', 'RATRIAL', 'RCT', 'RVISINF', 'RHEP24', 'RASP3', *(f'RDEF{i}' for i in range(1, 9))]; CATS = ['SEX', 'RCONSC', 'STYPE', *YN]; NUMS = ['AGE', 'RDELAY', 'RSBP']
OUT = {'dead': ((1,), 'EXPD6'), 'dead or dependent': ((1, 2), 'EXPDD')}; MODELS = ['published', 'age', 'bedside', 'logistic', 'naive-bayes', 'forest', 'boosting']; LEAST, TOL, FOLDS = 10, 1e-3, 5
def table(path):
    d = pd.read_csv(path, encoding='latin-1', low_memory=False, usecols=lambda c: c.strip().upper() in {'HOSPNUM', 'CNTRYNUM', 'OCCODE', 'EXPDD', 'EXPD6', *NUMS, *CATS}); d.columns = [c.strip().upper() for c in d.columns]; flow = [('patients', len(d))]
    for c in ('HOSPNUM', 'CNTRYNUM', 'OCCODE', 'EXPDD', 'EXPD6', *NUMS): d[c] = pd.to_numeric(d[c], errors='coerce')
    d = d[d.OCCODE.isin([1, 2, 3, 4])]; flow.append(('known outcome', len(d))); d = d[d.HOSPNUM.notna() & d.CNTRYNUM.notna()].reset_index(drop=True); flow.append(('known hospital', len(d)))
    for c in CATS: d[c] = d[c].fillna('?').astype(str).str.strip().str.upper()
    return d, flow
def fit(d, y, name, seed=0):
    from sklearn.ensemble import HistGradientBoostingClassifier, RandomForestClassifier
    from sklearn.isotonic import IsotonicRegression
    from sklearn.linear_model import LogisticRegression
    from sklearn.naive_bayes import GaussianNB
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import StandardScaler
    num = d[NUMS].fillna(d[NUMS].median()); Z = np.c_[num, pd.get_dummies(d[CATS])].astype(float); few = np.c_[num.AGE, d.RCONSC != 'F', d.STYPE == 'TACS', (d[[f'RDEF{i}' for i in range(1, 9)]] == 'Y').sum(1)].astype(float); one = num[['AGE']].to_numpy(float); known = d[[name]].fillna(d[name].median()).to_numpy(float)
    lr = lambda: make_pipeline(StandardScaler(), LogisticRegression(max_iter=2000)); zoo = {'published': None, 'age': (one, lr), 'bedside': (few, lr), 'logistic': (Z, lr), 'naive-bayes': (Z, lambda: GaussianNB(var_smoothing=1e-3)), 'forest': (Z, lambda: RandomForestClassifier(300, min_samples_leaf=20, n_jobs=4, random_state=0)), 'boosting': (Z, lambda: HistGradientBoostingClassifier(learning_rate=.05, max_iter=100, min_samples_leaf=50, random_state=0))}
    rng = np.random.default_rng(seed); fold = rng.permutation(len(y)) % FOLDS; half = 1 + rng.integers(0, 2, len(y)); h = d.HOSPNUM.to_numpy(); out = {f'{m}|{v}': np.empty(len(y)) for m in MODELS for v in ('global', 'local')}
    for k in range(FOLDS):
        te, ca = fold == k, fold == (k + 1) % FOLDS; tr = ~(te | ca)
        for m in MODELS:
            if zoo[m] is None: s = known[:, 0]
            else: X, f = zoo[m]; s = f().fit(X[tr], y[tr]).predict_proba(X)[:, 1]
            g = np.clip(IsotonicRegression(out_of_bounds='clip').fit(s[ca], y[ca]).predict(s), .002, .998); f = np.log(g / (1 - g)); shift = np.zeros(int(h.max()) + 1)
            for q in np.unique(h):                                     # one logistic shift per hospital with a normal prior of variance 1/4
                j = ca & (h == q); x = 0.
                for _ in range(30): p = 1 / (1 + np.exp(-f[j] - x)); x += np.clip(((y[j] - p).sum() - 4 * x) / ((p * (1 - p)).sum() + 4), -1, 1)
                shift[int(q)] = x
            out[f'{m}|global'][te] = g[te]; out[f'{m}|local'][te] = 1 / (1 + np.exp(-f - shift[h.astype(int)]))[te]
    return out, half
def one(j):
    import private_variation as pv
    A, B, v, (X, Y1, Y2) = j; t = time.time(); r = {}
    for tag, (XA, XB, p) in (('all', X), ('1', Y1), ('2', Y2)):
        U, P = pencil(XA, XB, p); two, w2 = pairs(U, P); a = audit(U, P, 2e-5 if tag == 'all' else 1e-3); w, best = (a['w'], a['best']) if a['best'] > two else (w2, two); r[tag] = (U, P, w2, w); d = np.diag(U) / np.diag(P)
        if tag == 'all': o = dict(A=A, B=B, version=v, single=float(d.max()), pair=float(two), best=float(best), upper=float(max(a['upper'], two)), groups=int((w > 1e-3).sum()), criterion=float(pv.bound(U, P)[1]))
    c = [(value(r[t][0], r[t][1], r[s][3]) - value(r[t][0], r[t][1], r[s][2]), value(r[t][0], r[t][1], r[s][3]), value(r[s][0], r[s][1], r[s][3])) for s, t in (('1', '2'), ('2', '1'))]
    return o | dict(carried=float(np.mean([x[0] for x in c])), win_new=float(np.mean([x[1] for x in c])), win_old=float(np.mean([x[2] for x in c])), sec=time.time() - t)
def study(S, y, h, half, models):
    ok = [q for q in np.unique(h) if all(min(y[(h == q) & (half == t)].sum(), (1 - y[(h == q) & (half == t)]).sum()) >= LEAST for t in (1, 2))]; k = np.isin(h, ok); g = np.searchsorted(ok, h[k]); K = len(ok); yy, hh = y[k], half[k]; assert K >= 3, 'fewer than three groups are large enough'; jobs = []; M = {}
    for t in (0, 1, 2):
        m = hh > 0 if t == 0 else hh == t; M[t] = np.bincount(g[m], yy[m], K) / np.bincount(g[m], minlength=K)
        for n in models:
            for v in ('global', 'local'): M[t, n, v] = cross_matrix(np.unique(S[f'{n}|{v}'][k][m], return_inverse=True)[1], yy[m], g[m], K)
    for v in ('global', 'local'):
        for a, b in itertools.permutations(models, 2): jobs.append((a, b, v, [(M[t, a, v], M[t, b, v], M[t]) for t in (0, 1, 2)]))
    with Pool(5) as pool: R = pool.map(one, jobs, chunksize=2)
    size = np.bincount(g); o = dict(groups=K, people=int(k.sum()), events=int(yy.sum()), smallest=int(size.min()), largest=int(size.max()), comparisons=R); l = np.array([r['upper'] - r['pair'] for r in R])
    s = o['summary'] = dict(above=int((l > TOL).sum()), of=len(R), median_loss=float(np.median(l)), largest_loss=float(l.max()), gap=float(max(r['upper'] - r['best'] for r in R)), carried=float(np.mean([r['carried'] for r in R])), kept=float(sum(r['win_new'] for r in R) / sum(r['win_old'] for r in R)), shown=int(sum(r['criterion'] <= TOL for r in R)), used=float(np.median([r['groups'] for r in R])), used_most=int(max(r['groups'] for r in R)))
    print(f"  {K} groups of {size.min()} to {size.max()} people, {o['people']} people, {o['events']} events\n  loss above {TOL} in {s['above']} of {s['of']}, median {s['median_loss']:.5f}, largest {s['largest_loss']:.5f}, bound minus best blend at most {s['gap']:.1e}; groups in the best blend: median {s['used']:.0f}, most {s['used_most']}\n  carried to the other half: mean {s['carried']:+.5f}; share of the win that is kept {s['kept']:+.2f}; criterion at most {TOL} in {s['shown']}; slowest {max(r['sec'] for r in R):.1f} s", flush=True); return o
def full(path):
    d, flow = table(path); print('; '.join(f'{k}: {v}' for k, v in flow), flush=True); o = dict(flow=flow, parts={})
    for tag, (codes, name) in OUT.items():
        y = d.OCCODE.isin(codes).to_numpy().astype(int); S, half = fit(d, y, name); from sklearn.metrics import roc_auc_score as auc
        print(f'{tag}: {y.mean():.3f} of the patients; AUROC ' + ', '.join(f"{m} {auc(y, S[m + '|global']):.3f}" for m in MODELS), flush=True); o[f'auroc {tag}'] = {k: float(auc(y, s)) for k, s in S.items()}
        for what, h in (('hospitals', d.HOSPNUM.to_numpy()), ('countries', d.CNTRYNUM.to_numpy())): print(f'{tag}, {what}'); o['parts'][f'{tag}, {what}'] = study(S, y, h, half, MODELS)
    return o
def verdict(o):
    A = {w: [r for k, x in o['parts'].items() if k.endswith(w) for r in x['comparisons']] for w in ('hospitals', 'countries')}; above = {w: sum(r['upper'] - r['pair'] > TOL for r in R) for w, R in A.items()}; car = {k: x['summary']['carried'] for k, x in o['parts'].items()}; kept = {w: sum(r['win_new'] for r in R) / sum(r['win_old'] for r in R) for w, R in A.items()}; shown = sum(r['criterion'] <= TOL for R in A.values() for r in R)
    V = [(f'hospitals: a loss above {TOL} in at most {HOSP} of 168', above['hospitals'] <= HOSP, above['hospitals']), (f'countries: a loss above {TOL} in at most {COUN} of 168', above['countries'] <= COUN, above['countries']), ('the mean of carried is between -0.001 and 0.001 in all four parts', max(map(abs, car.values())) <= 1e-3, max(car.values(), key=abs)), ('hospitals: less than one half of the win is kept', kept['hospitals'] < .5, kept['hospitals']), (f'the criterion shows an extra win of at most {TOL} in at least {SHOWN} of 336', shown >= SHOWN, shown)]
    o['verdict'] = dict(predictions=[dict(text=t, holds=bool(h), value=float(x)) for t, h, x in V], dropped=bool(above['hospitals'] > 42), kept=kept, carried=car)
    for i, (t, h, x) in enumerate(V, 1): print(f"prediction {i}, {t}: {x:.6g}, {'HOLDS' if h else 'FAILS'}", flush=True)
HOSP, COUN, SHOWN = 8, 4, 250
def fake(path, n=19435, H=467, C=36):
    rng = np.random.default_rng(0); size = rng.lognormal(0, 1.1, H); h = rng.choice(H, n, p=size / size.sum()); c = rng.integers(0, C, H)[h]; sev = rng.normal(size=n) + rng.normal(0, .3, H)[h]; yn = lambda w: np.where(rng.random(n) < 1 / (1 + np.exp(1 - w * sev)), 'Y', 'N'); u = rng.random(n); dead, dep = u < 1 / (1 + np.exp(1.5 - sev)), u < 1 / (1 + np.exp(-.6 - sev))
    pd.DataFrame(dict(HOSPNUM=h + 1, CNTRYNUM=c + 1, RDELAY=rng.integers(1, 49, n), RCONSC=np.where(sev > 2, 'U', np.where(sev > .9, 'D', 'F')), SEX=rng.choice(['M', 'F'], n), AGE=np.clip(72 + 11 * (.3 * sev + rng.normal(size=n)), 16, 99).astype(int), RSBP=np.clip(rng.normal(160, 27, n), 70, 295).astype(int), STYPE=np.where(sev + rng.normal(size=n) > 1, 'TACS', rng.choice(['PACS', 'LACS', 'POCS', 'OTH'], n)), **{x: yn(w) for x, w in zip(YN, rng.uniform(0, 1, len(YN)))}, EXPDD=np.clip(1 / (1 + np.exp(-.6 - sev - rng.normal(size=n))), .01, .99), EXPD6=np.clip(1 / (1 + np.exp(1.5 - sev - rng.normal(size=n))), .01, .99), OCCODE=np.where(rng.random(n) < .01, 9, np.where(dead, 1, np.where(dep, 2, np.where(rng.random(n) < .5, 3, 4)))))).to_csv(path, index=False)
def rehearse(cut, seed):
    """as many groups as a trial may have: up to two groups of 60 to 600 people out of every state"""
    d = np.load(f'data/scores_{cut}.npz'); k = d['part'] == 3; st, y = d['state'][k], d['y'][k].astype(int); names = ['logistic', 'logistic-3', 'naive-bayes', 'tree-6', 'forest', 'boosting', 'boosting-3']; names = [m for m in names if f'{m}|global' in d.files]; S = {f'{m}|{v}': d[f'{m}|{v}'][k] for m in names for v in ('global', 'local')}; rng = np.random.default_rng(seed); h = np.full(len(y), -1); half = np.zeros(len(y), int); q = 0
    for s in np.unique(st):
        i = rng.permutation(np.flatnonzero(st == s)); at = 0
        for size in np.exp(rng.uniform(np.log(60), np.log(600), 2)).astype(int):
            if at + size <= len(i): j = i[at:at + size]; h[j] = q; half[j] = 1 + np.arange(size) % 2; q += 1; at += size
    m = h >= 0; print(f'income above {cut}, draw {seed}', flush=True); return study({a: s[m] for a, s in S.items()}, y[m], h[m], half[m], names)
if __name__ == '__main__':
    t0 = time.time(); mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == 'dry':
        with tempfile.TemporaryDirectory() as t: fake(f'{t}/ist.csv'); verdict(full(f'{t}/ist.csv'))
    elif mode == 'rehearse': json.dump([{'cut': c, 'draw': s, **rehearse(c, s)} for c in (50000,) for s in range(4)], open('results/stroke_rehearsal.json', 'w'), indent=1)
    elif mode == 'run':
        assert os.path.exists('study/prereg_stroke.lock'), 'the plan is not locked yet'; assert not os.path.exists('results/stroke_hospitals.json'), 'the locked run happens once'
        o = full('data/stroke/ist.csv'); verdict(o); json.dump(o, open('results/stroke_hospitals.json', 'w'), indent=1)
    elif mode == 'verdict': verdict(json.load(open('results/stroke_hospitals.json')))
    else: sys.exit(__doc__)
    print(f'{time.time() - t0:.0f} s')
