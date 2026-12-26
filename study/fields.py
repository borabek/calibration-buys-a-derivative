"""Study S12 (study/prereg_fields.md): one protocol for three new fields, loans and road casualties in two countries.
fields.py rehearse FIELD  models fitted on the first early years and compared on the last early years
fields.py run FIELD       models fitted on all early years and compared on the later years, once; refuses without study/prereg_fields.lock
fields.py verdict         the locked predictions against the stored results
Data, in data/fields: US Small Business Administration, 7(a) loans; Department for Transport, reported casualties; National Highway Traffic Safety Administration, FARS.
Eight models per field, each calibrated for the whole field (global) and inside each group (local). Every loan and every person counts once. In a part all 56 ordered pairs of models are compared.
  pair      best win over blends of at most two groups, exact        upper     certified upper bound on the win over all blends
  near      best win found over the blends in which every group keeps its weight of the later years up to a factor 1.5        near_up   certified upper bound on it"""
import csv, io, itertools, json, os, sys, time, zipfile
from multiprocessing import Pool
import numpy as np, pandas as pd
sys.path[:0] = ['checks', 'study']
from blend_audit import audit, cross_matrix, pairs, pencil
MODELS = ['logistic-3', 'logistic', 'naive-bayes', 'tree-6', 'tree-10', 'forest', 'boosting-3', 'boosting']; FACTOR, LEAST, TOL = 1.5, 200, 2e-4
FIELDS = {'loans': dict(groups=('state', 'lender'), nums=['amount', 'share', 'jobs'], cats=['method', 'sector', 'form', 'age', 'revolver', 'franchise'], few=['amount', 'share', 'form'], early=[range(2000, 2007), range(2007, 2010)], late=range(2010, 2015)),
          'uk': dict(groups=('force',), nums=['person_age', 'hour', 'vehicles', 'casualties', 'speed'], cats=['role', 'sex', 'kind', 'walk', 'road', 'light', 'weather', 'surface', 'urban', 'day', 'junction'], few=['person_age', 'speed', 'role'], early=[[2021], [2022]], late=[2023, 2024]),
          'us': dict(groups=('state',), nums=['person_age', 'hour', 'vehicles', 'model_year'], cats=['role', 'sex', 'seat', 'belt', 'bag', 'body', 'impact', 'crash', 'roll', 'fire', 'rural', 'light'], few=['person_age', 'vehicles', 'role'], early=[[2018, 2019], [2021, 2022]], late=[2023, 2024])}

def loans(years):
    years = [str(y) for y in years]; name = 'FOIA_7a_FY2000_FY2009' if int(years[0]) < 2010 else 'FOIA_7a_FY2010_FY2019'; rows = []
    with open(f'data/fields/loans/{name}_asof_260930.csv', encoding='latin-1') as f:
        for x in csv.DictReader(f):
            if x['ApprovalFY'] in years and x['LoanStatus'] in ('P I F', 'PIF', 'CHGOFF'):        # loans still open or cancelled have no outcome
                g, s = float(x['GrossApproval'] or 'nan'), float(x['SBAGuaranteedApproval'] or 'nan')
                rows.append((x['ProjectState'], x['LocationID'], np.log(max(g, 1)), s / max(g, 1), float(x['JobsSupported'] or 'nan'), x['ProcessingMethod'], x['NaicsCode'][:2], x['BusinessType'], x['BusinessAge'], x['RevolverStatus'], str(x['FranchiseCode'] not in ('', '00000', '0')), int(x['LoanStatus'] == 'CHGOFF')))
    return pd.DataFrame(rows, columns=['state', 'lender', 'amount', 'share', 'jobs', 'method', 'sector', 'form', 'age', 'revolver', 'franchise', 'y'])
def uk(years):
    out = []
    for y in years:
        c = pd.read_csv(f'data/fields/roads_uk/collision-{y}.csv', low_memory=False, dtype={'collision_index': str}); p = pd.read_csv(f'data/fields/roads_uk/casualty-{y}.csv', low_memory=False, dtype={'collision_index': str}); d = p.merge(c, on='collision_index', validate='m:1')
        out.append(pd.DataFrame(dict(force=d.police_force.astype(str), person_age=d.age_of_casualty.where(d.age_of_casualty >= 0), hour=pd.to_numeric(d.time.str[:2], errors='coerce'), vehicles=d.number_of_vehicles, casualties=d.number_of_casualties, speed=d.speed_limit.where(d.speed_limit > 0),
            role=d.casualty_class, sex=d.sex_of_casualty, kind=d.casualty_type, walk=d.pedestrian_location, road=d.road_type, light=d.light_conditions, weather=d.weather_conditions, surface=d.road_surface_conditions, urban=d.urban_or_rural_area, day=d.day_of_week, junction=d.junction_detail, y=(d.casualty_severity <= 2).astype(int))))
    return pd.concat(out, ignore_index=True)
def us(years):
    out = []
    for y in years:
        with zipfile.ZipFile(f'data/fields/roads_us/FARS{y}.zip') as z:
            get = lambda n: pd.read_csv(io.BytesIO(z.read(next(i for i in z.namelist() if i.lower().split('/')[-1] == n))), encoding='latin-1', low_memory=False); p, a = get('person.csv'), get('accident.csv')
        d = p.merge(a[['ST_CASE', 'LGT_COND']], on='ST_CASE', validate='m:1'); d = d[d.INJ_SEV.isin([0, 1, 2, 3, 4, 5])]; ok = lambda c, top: d[c].where(d[c].between(0, top))       # people with unknown injuries are left out
        out.append(pd.DataFrame(dict(state=d.STATE.astype(str), person_age=ok('AGE', 120), hour=ok('HOUR', 23), vehicles=d.VE_FORMS, model_year=d.MOD_YEAR.where(d.MOD_YEAR.between(1900, 2030)), role=d.PER_TYP, sex=d.SEX, seat=d.SEAT_POS, belt=d.REST_USE, bag=d.AIR_BAG, body=d.BODY_TYP, impact=d.IMPACT1, crash=d.MAN_COLL, roll=d.ROLLOVER, fire=d.FIRE_EXP, rural=d.RUR_URB, light=d.LGT_COND, y=(d.INJ_SEV == 4).astype(int))))
    return pd.concat(out, ignore_index=True)
LOAD = dict(loans=loans, uk=uk, us=us)

def fit(F, d, target, seed=0):
    """models on 60% of the early records, calibration on 40%; scores of the target, global, and local for every kind of group"""
    from sklearn.compose import ColumnTransformer
    from sklearn.ensemble import HistGradientBoostingClassifier, RandomForestClassifier
    from sklearn.impute import SimpleImputer
    from sklearn.isotonic import IsotonicRegression
    from sklearn.linear_model import LogisticRegression
    from sklearn.naive_bayes import GaussianNB
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import OneHotEncoder, StandardScaler
    from sklearn.tree import DecisionTreeClassifier
    r = np.random.default_rng(seed).random(len(d)); top = min(1, 250000 / len(d)); tr, ca = d[r < .6 * top], d[(r >= .6 * top) & (r < top)]; num = lambda: make_pipeline(SimpleImputer(strategy='median', add_indicator=False), StandardScaler()); hot = lambda: OneHotEncoder(handle_unknown='infrequent_if_exist', min_frequency=100, sparse_output=False, dtype=np.float32)
    text = lambda t: t.assign(**{c: t[c].astype(str) for c in F['cats']}); full = ColumnTransformer([('n', num(), F['nums']), ('c', hot(), F['cats'])]).fit(text(tr)); a = [c for c in F['few'] if c in F['nums']]; b = [c for c in F['few'] if c in F['cats']]; small = ColumnTransformer([('n', num(), a), ('c', hot(), b)]).fit(text(tr))
    T = [(small.transform(text(t)).astype('f4'), full.transform(text(t)).astype('f4')) for t in (tr, ca, target)]; y, yc = tr.y.to_numpy(), ca.y.to_numpy(); logit = lambda v: np.log(v / (1 - v)); out = {}
    zoo = {'logistic-3': (0, LogisticRegression(max_iter=1000)), 'logistic': (1, LogisticRegression(max_iter=1000)), 'naive-bayes': (1, GaussianNB(var_smoothing=1e-3)), 'tree-6': (1, DecisionTreeClassifier(max_depth=6, random_state=0)), 'tree-10': (1, DecisionTreeClassifier(max_depth=10, min_samples_leaf=50, random_state=0)),
           'forest': (1, RandomForestClassifier(200, min_samples_leaf=20, n_jobs=5, random_state=0)), 'boosting-3': (0, HistGradientBoostingClassifier(random_state=0)), 'boosting': (1, HistGradientBoostingClassifier(random_state=0))}
    for n in MODELS:
        w, m = zoo[n]; m.fit(T[0][w], y); rc, rt = (m.predict_proba(t[w])[:, 1] for t in T[1:]); iso = IsotonicRegression(out_of_bounds='clip').fit(rc, yc); gc, gt = (np.clip(iso.predict(x), .001, .999) for x in (rc, rt)); out[n, 'global'] = gt
        for k in F['groups']:
            lo = gt.copy(); c, q = ca[k].to_numpy(), target[k].to_numpy()
            for s in np.unique(q):                                      # a group with fewer than 200 early records keeps the global calibration
                i = c == s
                if i.sum() < 200 or min(yc[i].sum(), (1 - yc[i]).sum()) < 20: continue
                l = LogisticRegression(C=1e6, max_iter=1000).fit(logit(gc[i])[:, None], yc[i])
                if l.coef_[0, 0] > 0: lo[q == s] = l.predict_proba(logit(gt[q == s])[:, None])[:, 1]
            out[n, 'local', k] = lo
    return out

def fill(c, lo, hi):
    """a blend between the limits that maximises a linear function"""
    v = lo.copy(); left = 1 - v.sum()
    for i in np.argsort(-c): t = min(hi[i] - lo[i], left); v[i] += t; left -= t
    return v
def climb(M, v, lo, hi, steps=3000):
    """local ascent of v'Mv between the limits, moving weight between two groups at a time"""
    v = v.copy(); g = M @ v
    for _ in range(steps):
        up, dn = np.where(v < hi - 1e-13, g, -np.inf), np.where(v > lo + 1e-13, g, np.inf); i, j = int(up.argmax()), int(dn.argmin()); gain = g[i] - g[j]
        if not gain > 1e-15: break
        q = M[i, i] + M[j, j] - 2 * M[i, j]; t = min(hi[i] - v[i], v[j] - lo[j]); t = t if q >= 0 else min(t, -gain / q); v[i] += t; v[j] -= t; g += t * (M[:, i] - M[:, j])
    return v
def ceiling(M, b, lo, hi, share=1.):
    """upper bound on v'Mv between the limits. Each square v_i^2 is replaced by its chord, with multipliers that make the rest concave; then a tangent at a point found from b. `share` is for tests only"""
    R = hi - lo; Q = np.eye(len(b)) - np.outer(R, R) / (R @ R); lam = share * max(np.linalg.eigvalsh(Q @ (M * np.outer(R, R)) @ Q)[-1], 0) * (1 + 1e-9) + 1e-18; d = lam / R**2; N = M - np.diag(d); c = d * (lo + hi); v = b.copy(); g = 2 * N @ v + c
    for _ in range(20000):
        up, dn = np.where(v < hi - 1e-13, g, -np.inf), np.where(v > lo + 1e-13, g, np.inf); i, j = int(up.argmax()), int(dn.argmin()); gain = g[i] - g[j]
        if not gain > 1e-12: break
        q = N[i, i] + N[j, j] - 2 * N[i, j]; t = min(hi[i] - v[i], v[j] - lo[j], gain / max(-2 * q, 1e-300)); v[i] += t; v[j] -= t; g += 2 * t * (N[:, i] - N[:, j])
    return float(v @ N @ v + c @ v - (d * lo * hi).sum() + g @ (fill(g, lo, hi) - v))
def near(U, P, w, f=FACTOR, starts=60):
    """largest win over the blends with w/f <= v <= f w: a blend that attains `best`, and the bound `ceiling` for the form U - best P"""
    lo, hi = w / f, np.minimum(w * f, 1); r = np.random.default_rng(0); val = lambda v: (v @ U @ v) / (v @ P @ v); best, b = val(w), w
    for v in [w, *(fill(r.normal(size=len(w)), lo, hi) for _ in range(starts))]:
        t = val(v)
        for _ in range(30):
            v = climb(U - t * P, v, lo, hi); n = val(v)
            if n <= t + 1e-13: break
            t = n
        if val(v) > best: best, b = val(v), v
    return best, b, ceiling(U - best * P, b, lo, hi)
def one(a):
    A, B, XA, XB, p, w = a; U, P = pencil(XA, XB, p); two = pairs(U, P)[0]; r = audit(U, P, 2e-5); single = np.diag(U) / np.diag(P); best, b, ub = near(U, P, w); lo, hi = w / FACTOR, np.minimum(w * FACTOR, 1); e = [p @ fill(p, lo, hi), p @ fill(-p, lo, hi)]; pq = min(x * (1 - x) for x in e)
    return dict(A=A, B=B, today=float(w @ U @ w / (w @ P @ w)), single=float(single.max()), wins=int((single > 0).sum()), pair=float(two), best=float(max(r['best'], two)), upper=float(max(r['upper'], two)), near=float(best), near_up=float(best + max(ub, 0) / pq), free=int(((b > lo + 1e-10) & (b < hi - 1e-10)).sum()), near_v=[float(x) for x in b], best_v=[float(x) for x in (r['w'] if r['best'] > two else pairs(U, P)[1])])
def compare(field, early, target):
    F = FIELDS[field]; t0 = time.time(); S = fit(F, early, target); y = target.y.to_numpy(); print(f'{field}: fitted on {len(early)}, compared on {len(target)}, rate {y.mean():.3f}, {time.time() - t0:.0f} s', flush=True); out = dict(field=field, early=len(early), target=len(target), rate=float(y.mean()), parts={})
    np.savez_compressed(f'data/fields/scores_{field}.npz', y=y, **{k: target[k].to_numpy().astype(str) for k in F['groups']}, **{'|'.join(a): x for a, x in S.items()})
    for k in F['groups']:
        q = target[k].to_numpy(); n = pd.crosstab(q, y); keep = n.index[(n[0] >= LEAST) & (n[1] >= LEAST)]; m = np.isin(q, keep); g = np.unique(q[m], return_inverse=True)[1]; K = len(keep); w = np.bincount(g) / m.sum(); p = np.bincount(g, y[m]) / np.bincount(g)
        for v in ('global', 'local'):
            s = {a: (S[a, 'global'] if v == 'global' else S[a, 'local', k])[m] for a in MODELS}; X = {a: cross_matrix(np.unique(s[a], return_inverse=True)[1], y[m], g, K) for a in MODELS}
            err = {a: float(sum(np.abs(np.bincount(g * 10 + np.minimum((s[a] * 10).astype(int), 9), y[m] - s[a], K * 10)) .reshape(K, 10).sum(1) / np.bincount(g)) / K) for a in MODELS}; P = np.outer(p, 1 - p); auc = {a: float(w @ X[a] @ w / (w @ P @ w)) for a in MODELS}
            with Pool(5) as pool: R = pool.map(one, [(a, b, X[a], X[b], p, w) for a, b in itertools.permutations(MODELS, 2)], chunksize=1)
            out['parts'][f'{field} {k} {v}'] = dict(names=[str(x) for x in np.unique(q[m])], groups=K, people=int(m.sum()), rates=[float(p.min()), float(p.max())], auc=auc, error=err, runs=R); print(show(f'{field} {k} {v}', out['parts'][f'{field} {k} {v}']), flush=True)
    return out
def facts(part):
    """the numbers that the predictions speak about"""
    R = part['runs']; l = np.array([r['upper'] - r['pair'] for r in R]); a = part['auc']; reg = {m: max([0] + [r['near'] for r in R if r['A'] == m]) for m in MODELS}; ahead = [r for r in R if r['today'] < 0]
    return dict(loss=int((l > TOL).sum()), most=float(l.max()), every=sum(r['wins'] == 0 and r['best'] > 1e-6 for r in R), sure=sum(r['near_up'] < 0 for r in ahead), flips=sum(r['near'] > 1e-6 for r in ahead), top=max(a, key=a.get), safest=min(reg, key=reg.get), regret=float(min(reg.values())), rtop=float(reg[max(a, key=a.get)]),
                gap=float(max(r['near_up'] - r['near'] for r in R)), free=max(r['free'] for r in R), move=float(max(r['near'] - r['today'] for r in R)), named=sorted(f"{r['A']} > {r['B']}" for r in ahead if r['near'] > 1e-6), hidden=sorted(f"{r['A']} > {r['B']}" for r in R if r['wins'] == 0 and r['best'] > 1e-6))
def show(tag, part):
    f = facts(part); a = part['auc']
    return (f"{tag}: {part['groups']} groups, {part['people']} records, rates {part['rates'][0]:.3f} to {part['rates'][1]:.3f}; AUROC {min(a.values()):.4f} to {max(a.values()):.4f}; calibration error {np.mean(list(part['error'].values())):.4f}\n  all blends: more than {TOL} above the best pair {f['loss']} of 56, largest {f['most']:.6f}; ahead in every group and behind on a blend {f['every']} {f['hidden']}\n"
            f"  weights within a factor {FACTOR}: order today changes in {f['flips']} of 28 {f['named']}, certified not to change in {f['sure']}; largest movement {f['move']:.5f}, largest gap of the bound {f['gap']:.6f}, free groups at most {f['free']}; best today {f['top']} (can lose {f['rtop']:.5f}), safest {f['safest']} ({f['regret']:.5f})")
if __name__ == '__main__':
    t0 = time.time(); mode = sys.argv[1] if len(sys.argv) > 1 else ''; field = sys.argv[2] if len(sys.argv) > 2 else ''
    if mode == 'verdict': import fields_verdict; sys.exit(fields_verdict.main())
    if mode not in ('rehearse', 'run') or field not in FIELDS: sys.exit(__doc__)
    name = f'results/fields_{field}.json' if mode == 'run' else f'results/fields_rehearsal_{field}.json'; F = FIELDS[field]; L = LOAD[field]
    if mode == 'run': assert os.path.exists('study/prereg_fields.lock'), 'the plan is not locked yet'; assert not os.path.exists(name), 'the locked run happens once'
    early = [L(e) for e in F['early']]; o = compare(field, *early) if mode == 'rehearse' else compare(field, pd.concat(early, ignore_index=True), L(F['late'])); json.dump(o, open(name, 'w'), indent=1); print(f'{time.time() - t0:.0f} s')
