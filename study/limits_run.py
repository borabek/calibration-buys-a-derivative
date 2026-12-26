"""How far each condition of the certificates can be moved, on the 2024 survey with plans from 2023. These runs were made after the results of the registered run were known, so they
describe the method and are not a new test. For every problem a grid is searched and the last value with a bound below zero is kept.
bunch: households drawn in bunches of at most D. weight: weights off by a share up to e. cap: no household is cut and none in the population weighs more than 8000 (the heaviest in the
samples of 2022, 2023 and 2024 weighs 5154). missing: average precision when any people add up to the share e to both outcomes of every group. joint: bunches, weights off by
1/50 and the cap 8000 together.
Usage: limits_run.py search | keep | check"""
import json, subprocess, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
OLD, NEW, OUT = '2023', '2024', 'results/limits_2024.json'; CAP = 8000; W = F(1, 50)
A = ['regions', 'divisions', 'large:20000', 'large:10000']; P = ['regions', 'divisions', 'large:30000']; first = lambda *x: [F(*map(int, v.split('/'))) for v in x]
GRID = ([('bunch', 'auroc', s, v) for s, g in zip(A, [(45, 60, 80, 100), (10, 14, 20), (3, 4, 5), (2, 3)]) for v in g] + [('bunch', 'ap', s, v) for s, g in zip(P, [(14, 20, 30), (3, 4, 5), (2, 3, 4)]) for v in g]
    + [('weight', 'auroc', s, v) for s, g in zip(A, [('1/10', '1/8', '1/7', '1/6'), ('1/10', '1/8', '1/7', '1/6'), ('1/14', '1/10', '1/8'), ('1/33', '1/20', '1/14')]) for v in first(*g)] + [('weight', 'ap', s, v) for s, g in zip(P, [('1/33', '1/20', '1/14'), ('1/50', '1/33', '1/20'), ('1/50', '1/33', '1/20')]) for v in first(*g)]
    + [('cap', 'auroc', s, CAP) for s in A] + [('cap', 'ap', s, CAP) for s in P] + [('missing', 'ap', s, v) for s, g in zip(P, [('1/100', '3/200', '1/50'), ('1/200', '1/100', '3/200'), ('1/200', '1/100', '3/200')]) for v in first(*g)]
    + [('joint', 'auroc', s, v) for s, g in zip(A[:3], [(5, 10, 20, 30), (2, 3, 5, 7), (1, 2)]) for v in g] + [('joint', 'ap', 'regions', v) for v in (1, 2, 3, 5, 7)])
def one(a, keep=False):
    kind, m, s, v = a
    if kind == 'missing': import guarded_certificate as gc; r = gc.run(OLD, NEW, s, v, keep=keep, folder='data/certificates/limits_')
    else:
        import loose_certificate as lc; kw = dict(bunch=dict(D=v), weight=dict(rho=v), cap=dict(tau=v), joint=dict(D=v, rho=W, tau=CAP))[kind]; r = lc.run(OLD, NEW, m, s, keep=keep, folder='data/certificates/limits_', **kw)
    b = r.get('final') if kind == 'missing' else r['bound']; r.update(kind=kind, value=str(v), result=b); return r
def star(a): return one(a, True)
def best(rows):
    """the last value of each grid with a bound below zero"""
    out = {}
    for r in rows:
        if r['result'] is not None and r['result'] < 0: k = r['kind'], r['metric'], r['sets']; out[k] = r if k not in out or F(r['value']) > F(out[k]['value']) else out[k]
    return out
def say(r): return f"{r['kind']:<8}{r['metric']:<6}{r['sets']:<12}{r['value']:>6}  bound {r['result'] if r['result'] is not None else 'none'}{'  (' + r['note'] + ')' if r['note'] else ''}"
def check(b):
    t = time.time(); run = 'CheckLoose' if b['kind'] != 'missing' else 'CheckDesign'; f = [f"../{b['file']}_{x}.txt" for x in ('plan', 'sample') + (('bunch',) if run == 'CheckLoose' else ())]
    x = subprocess.run(['../toolchain/lean-4.37.1-darwin_aarch64/bin/lake', 'env', 'lean', '--run', run + '.lean', *f], cwd='lean', capture_output=True, text=True); return b, (x.stdout + x.stderr).strip(), round(time.time() - t)
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'search':
        with Pool(4, maxtasksperchild=1) as p: rows = p.map(one, GRID, chunksize=1)
        json.dump(rows, open(OUT, 'w'), indent=1); print('\n'.join(map(say, rows)))
    if mode == 'keep':
        rows = json.load(open(OUT)); todo = [(r['kind'], r['metric'], r['sets'], int(r['value']) if r['kind'] in ('bunch', 'cap', 'joint') else F(r['value'])) for r in best(rows).values()]
        with Pool(4, maxtasksperchild=1) as p: kept = p.map(star, todo, chunksize=1)
        json.dump(kept, open(OUT.replace('.json', '_kept.json'), 'w'), indent=1); print('\n'.join(map(say, kept)))
    if mode == 'check':
        kept = json.load(open(OUT.replace('.json', '_kept.json'))); out = open(OUT.replace('.json', '_lean.txt'), 'w')
        with Pool(3) as p:
            for b, t, s in p.imap(check, kept, chunksize=1): print(say(b), '|', t, f'({s} s)', file=out, flush=True)
