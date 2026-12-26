"""Runs the registered family of certificates (study/prereg_certificates.md): robust_run.py 2019 (dry run) or robust_run.py 2022_2023 (once).
Main: eight certificates, error probability 1/160 each, so 1/20 for all of them together. Then five variants of each, 1/20 each: weights off by
up to 1/50; a joint law up to 10^8 times that of independent draws; weights cut at 2000 instead of 1000; each year alone.
Files for the exact check go to data/certificates; robust_run.py check runs lean/CheckDraws.lean on all of them."""
import json, os, subprocess, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
import robust_certificate as rc
FAMILY = [('auroc', 'regions'), ('auroc', 'divisions'), ('auroc', 'large:20000'), ('auroc', 'large:10000'), ('ap', 'regions'), ('ap', 'divisions'), ('ap', 'large:30000'), ('ap', 'large:20000')]
def one(a):
    kind, tag, m, s, kw = a; r = rc.run(tag, m, s, folder=f'data/certificates/{kind}_', **kw); r['kind'] = kind; return r
def show(r): return f"{r['kind']:<8} {r['tag']} {r['metric']:<5} {r['sets']:<11} {r['groups']:>2} groups, {r['households']} households, weight kept {r['kept']:.4f}: sample {r['sample']:+.4f}, planned {r['planned']}, bound {r['bound']}{' (' + r['note'] + ')' if r['note'] else ''}"
def lean(base):
    p = subprocess.run(['lake', 'env', 'lean', '--run', 'CheckDraws.lean', f'../{base}_plan.txt', f'../{base}_sample.txt'], cwd='lean', capture_output=True, text=True, env=dict(os.environ, PATH=os.path.abspath('toolchain/lean-4.37.1-darwin_aarch64/bin') + ':' + os.environ['PATH'])); return base, p.returncode == 0, (p.stdout + p.stderr).strip()
if __name__ == '__main__':
    os.makedirs('data/certificates', exist_ok=True); t0 = time.time()
    if sys.argv[1] == 'check':
        name = f'results/robust_{sys.argv[2]}.json'; R = json.load(open(name)); jobs = [r['file'] for r in R if r['file'] and (len(sys.argv) < 4 or r['kind'] in sys.argv[3].split(','))]; done = {}
        with Pool(4) as pool:
            for b, ok, text in pool.imap_unordered(lean, sorted(jobs, key=lambda b: (not b.startswith('data/certificates/main'), b)), chunksize=1): done[b] = ok; print(b.split('/')[-1], '|', text, f'| {time.time() - t0:.0f}s', flush=True)
        for r in R:
            if r['file'] in done: r['lean'] = done[r['file']]
        json.dump(R, open(name, 'w'), indent=1); print('all accepted' if all(done.values()) else 'SOME REJECTED', len(done))
    else:
        tag = sys.argv[1]; name = f'results/robust_{tag}.json'; assert tag == '2019' or not os.path.exists(name), 'the registered run happens once'
        J = [('main', tag, m, s, dict(delta=F(1, 160))) for m, s in FAMILY] + [('weights', tag, m, s, dict(rho=F(1, 50))) for m, s in FAMILY] + [('joint', tag, m, s, dict(logC=8)) for m, s in FAMILY] + [('cut', tag, m, s, dict(tau=2000)) for m, s in FAMILY]
        for y in tag.split('_') if '_' in tag else []: J += [(y, y, m, s, {}) for m, s in FAMILY]
        with Pool(3) as pool: R = pool.map(one, J, chunksize=1)
        json.dump(R, open(name, 'w'), indent=1); print('\n'.join(map(show, R))); print(f'{time.time() - t0:.0f}s')
