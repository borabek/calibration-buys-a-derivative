"""lean/CheckLoose.lean must accept sound files for samples in bunches and reject damaged copies of them. The files come from the simulated surveys of checks/loose_certificate.py."""
import importlib.util, os, subprocess, sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from multiprocessing import Pool
spec = importlib.util.spec_from_file_location('sim', 'checks/loose_certificate.py'); sim = importlib.util.module_from_spec(spec); spec.loader.exec_module(sim); DIR = 'data/certificates/damaged_loose_'
def lean(j):
    f = [f'../{j[0]}_{x}.txt' for x in ('plan', 'sample', 'bunch')]; x = subprocess.run(['../toolchain/lean-4.37.1-darwin_aarch64/bin/lake', 'env', 'lean', '--run', 'CheckLoose.lean', *f], cwd='lean', capture_output=True, text=True); return *j, x.returncode == 0 and 'ACCEPTED' in x.stdout, (x.stdout + x.stderr).strip()
if __name__ == '__main__':
    t0 = time.time(); os.makedirs('data/certificates', exist_ok=True); jobs = []
    for tag, seed in (('auroc', 3), ('ap', 3)):
        base = DIR + tag; r = next(x for x in (sim.problem((3, tag, s), base) for s in range(seed, 2000, 100)) if x[2] is not None); p, s, b = [open(f'{base}_{x}.txt').read() for x in ('plan', 'sample', 'bunch')]; D, root, delta = b.split(); h = p.split('\n')[0].split(); jobs.append((base, True)); print(tag, 'distance to the truth', round(r[2], 3), flush=True)
        def copy(name, plan=p, sample=s, bunch=b):
            for x, y in zip(('plan', 'sample', 'bunch'), (plan, sample, bunch)): open(f'{base}_{name}_{x}.txt', 'w').write(y)
            jobs.append((f'{base}_{name}', False))
        copy('bunches_twice_as_large', bunch=f'{2 * int(D)} {root} {delta}'); copy('bunches_twice_as_large_with_their_root', bunch=f'{2 * int(D)} {sim.lc.root(2 * int(D))} {delta}'); copy('root_too_small', bunch=f'{D} {F(root) * F(99, 100)} {delta}'); copy('no_bunches', bunch=f'0 {root} {delta}')
        if tag == 'auroc': rows = s.split('\n'); rows[0] = str(F(rows[0]) - F(1, 100) / (F(h[11]) - F(h[10]))); copy('other_error', bunch=f'{D} {root} 1/10'); copy('bound_lower_by_a_hundredth', sample='\n'.join(rows))
    good = []
    with Pool(3) as pool:
        for b, want, got, text in pool.imap_unordered(lean, jobs, chunksize=1): good.append(want == got); print('as expected' if want == got else 'WRONG', '|', b.split('damaged_loose_')[1], '|', text.split(' ')[-1] if text else '', flush=True)
    assert all(good); print(f'{len(good)} files, all as expected; {time.time() - t0:.0f}s')
