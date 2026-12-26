"""Runs the registered family of certificates without independence (study/prereg_design.md): design_run.py 2022 2023 (dry run) or design_run.py 2023 2024 (once).
The first year fixes the plan, the second is certified. Main: eight certificates, error probability 1/160 each, so 1/20 for all of them together. Then three variants of each, 1/20
each: weights off by up to 1/50; a joint law up to 10^8 times that of the design; weights cut at 2000 instead of 1000.
Files for the exact check go to data/certificates; design_run.py check NEW [kinds] runs lean/CheckDesign.lean on them."""
import json, os, subprocess, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
import design_certificate as dc
from robust_run import FAMILY, show
def one(a): kind, old, new, m, s, kw = a; r = dc.run(old, new, m, s, folder=f'data/certificates/design_{kind}_', **kw); r['kind'] = kind; return r
def lean(base):
    p = subprocess.run(['lake', 'env', 'lean', '--run', 'CheckDesign.lean', f'../{base}_plan.txt', f'../{base}_sample.txt'], cwd='lean', capture_output=True, text=True, env=dict(os.environ, PATH=os.path.abspath('toolchain/lean-4.37.1-darwin_aarch64/bin') + ':' + os.environ['PATH'])); return base, p.returncode == 0, (p.stdout + p.stderr).strip()
if __name__ == '__main__':
    os.makedirs('data/certificates', exist_ok=True); t0 = time.time()
    if sys.argv[1] == 'check':
        name = f'results/design_{sys.argv[2]}.json'; R = json.load(open(name)); jobs = [r['file'] for r in R if r['file'] and (len(sys.argv) < 4 or r['kind'] in sys.argv[3].split(','))]; done = {}
        with Pool(3) as pool:
            for b, ok, text in pool.imap_unordered(lean, sorted(jobs, key=lambda b: ('main' not in b, b)), chunksize=1): done[b] = ok; print(b.split('/')[-1], '|', text, f'| {time.time() - t0:.0f}s', flush=True)
        for r in R:
            if r['file'] in done: r['lean'] = done[r['file']]
        json.dump(R, open(name, 'w'), indent=1); print('all accepted' if all(done.values()) else 'SOME REJECTED', len(done))
    else:
        old, new = sys.argv[1:3]; name = f'results/design_{new}.json'; assert new != '2024' or not os.path.exists(name), 'the registered run happens once'
        J = [('main', old, new, m, s, dict(delta=F(1, 160))) for m, s in FAMILY] + [('weights', old, new, m, s, dict(rho=F(1, 50))) for m, s in FAMILY] + [('joint', old, new, m, s, dict(logC=8)) for m, s in FAMILY] + [('cut', old, new, m, s, dict(tau=2000)) for m, s in FAMILY]
        with Pool(4) as pool: R = pool.map(one, J, chunksize=1)
        json.dump(R, open(name, 'w'), indent=1); print('\n'.join(show(r) if 'groups' in r else f"{r['kind']:<8} {r['tag']} {r['metric']:<5} {r['sets']:<11} no plan ({r['note']})" for r in R)); print(f'{time.time() - t0:.0f}s')
