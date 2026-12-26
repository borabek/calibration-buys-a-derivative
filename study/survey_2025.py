"""Study S7, fixed before the survey file of 2025 was published (study/prereg_2025.md). Every constant comes from 2024.
survey_2025.py plan      the planned levels, without any file of 2025
survey_2025.py data CPI  scores the new file; CPI is the annual average of 2025 of the series CUUR0000SA0, published by the Bureau of Labor Statistics
survey_2025.py run       the certificates, once
survey_2025.py check     the exact check in Lean
survey_2025.py verdict   the predictions against the results
Main: eight certificates, error probability 1/160 each. Conditions: eighteen more, 1/20 each: bunches, weights off, no household cut with the cap 8000, missing people."""
import json, os, subprocess, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
OLD, NEW, OUT, DIR = '2024', '2025', 'results/survey_2025.json', 'data/certificates/s7_'
MAIN = [('main', m, s, F(1, 160)) for m, s in (('auroc', 'regions'), ('auroc', 'divisions'), ('auroc', 'large:20000'), ('auroc', 'large:10000'), ('ap', 'regions'), ('ap', 'divisions'), ('ap', 'large:30000'), ('ap', 'large:20000'))]
MORE = ([('bunch', *x) for x in (('auroc', 'regions', 30), ('auroc', 'divisions', 7), ('auroc', 'large:20000', 3), ('ap', 'regions', 10), ('ap', 'divisions', 2))]
    + [('weight', *x) for x in (('auroc', 'regions', F(1, 10)), ('auroc', 'divisions', F(1, 10)), ('auroc', 'large:20000', F(1, 20)), ('auroc', 'large:10000', F(1, 33)), ('ap', 'regions', F(1, 20)), ('ap', 'divisions', F(1, 50)))]
    + [('cap', *x) for x in (('auroc', 'regions', 8000), ('auroc', 'divisions', 8000), ('auroc', 'large:20000', 8000), ('ap', 'regions', 8000))]
    + [('missing', 'ap', s, e) for s, e in (('regions', F(1, 100)), ('divisions', F(1, 200)), ('large:30000', F(1, 200)))])
def one(a, plan=False):
    kind, m, s, v = a
    if kind == 'missing':
        import guarded_certificate as gc; r = dict(planned=None, bound=None, file=None, note='')
        if plan:
            try: r['planned'] = round(float(gc.final(gc.dc.plan_all(gc.open_guarded(OLD, s, v), 'ap', F(0), F(1, 20)).level, v)), 4)
            except (AssertionError, ValueError) as err: r['note'] = str(err)
        else: r = gc.run(OLD, NEW, s, v, folder=DIR); r['certified'], r['bound'] = r['bound'], r['final']
    elif kind == 'main': import design_certificate as dc; r = dc.run(OLD, NEW, m, s, delta=v, folder=DIR + 'main_', plan_only=plan)
    else: import loose_certificate as lc; r = lc.run(OLD, NEW, m, s, folder=DIR + kind + '_', plan_only=plan, **dict(bunch=dict(D=v), weight=dict(rho=v), cap=dict(tau=v))[kind])
    r.update(kind=kind, metric=m, sets=s, value=str(v)); return r
def planned(a): return one(a, True)
def check(r):
    run = 'CheckLoose' if r['kind'] in ('bunch', 'weight', 'cap') else 'CheckDesign'; f = [f"../{r['file']}_{x}.txt" for x in ('plan', 'sample') + (('bunch',) if run == 'CheckLoose' else ())]
    p = subprocess.run(['../toolchain/lean-4.37.1-darwin_aarch64/bin/lake', 'env', 'lean', '--run', run + '.lean', *f], cwd='lean', capture_output=True, text=True); return p.returncode == 0 and 'ACCEPTED' in p.stdout, (p.stdout + p.stderr).strip()
def show(r): return f"{r['kind']:<8}{r['metric']:<6}{r['sets']:<12}{r['value']:>6}  planned {r['planned']}  bound {r['bound']}" + (f"  ({r['note']})" if r['note'] else '')
if __name__ == '__main__':
    mode = sys.argv[1]; t0 = time.time()
    if mode == 'plan':
        with Pool(4, maxtasksperchild=1) as p: R = p.map(planned, MAIN + MORE, chunksize=1)
        json.dump(R, open('results/survey_2025_plan.json', 'w'), indent=1); print('\n'.join(map(show, R)))
    if mode == 'data':
        import robust_data as rd, design_data, pandas as pd, numpy as np
        rd.PATH[2025] = 'data/acs2025/csv_pus.zip'; rd.CUT[2025] = 50000 * float(sys.argv[2]) / 251.11; T = rd.raw([2025]); l = rd.levels(rd.score(T)); y = (T.PINCP.to_numpy() > rd.CUT[2025]).astype(int); hh = pd.factorize(T.home)[0]; w, st = T.PWGTP.to_numpy(), T.ST.to_numpy(); cell = pd.factorize(T.year.astype(np.int64) * 10**8 + T.ST.astype(np.int64) * 10**6 + T.PUMA)[0]; rd.save('2025', hh, *l, y, w, st, cell)
    if mode == 'run':
        assert not os.path.exists(OUT), 'the registered run happens once'
        with Pool(4, maxtasksperchild=1) as p: R = p.map(one, MAIN + MORE, chunksize=1)
        json.dump(R, open(OUT, 'w'), indent=1); print('\n'.join(map(show, R)))
    if mode == 'check':
        R = json.load(open(OUT)); todo = [r for r in R if r['file']]
        with Pool(3) as p:
            for r, (ok, text) in zip(todo, p.imap(check, todo, chunksize=1)): r['lean'] = ok; print(show(r), '|', text, flush=True)
        json.dump(R, open(OUT, 'w'), indent=1); print('all accepted' if all(r['lean'] for r in todo) else 'SOME REJECTED', len(todo))
    if mode == 'verdict':
        R = json.load(open(OUT)); P = json.load(open('study/predictions_2025.json')); b = {(r['kind'], r['metric'], r['sets']): r['bound'] if r.get('lean') else None for r in R}; held = {f"{p['kind']} {p['metric']} {p['sets']}": b[p['kind'], p['metric'], p['sets']] is not None and b[p['kind'], p['metric'], p['sets']] <= p['at_most'] for p in P}
        print('\n'.join(f'{k}: {"held" if v else "failed"}' for k, v in held.items())); print(sum(held.values()), 'of', len(held), 'held')
    print(f'{time.time() - t0:.0f}s')
