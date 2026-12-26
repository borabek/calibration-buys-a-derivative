"""lean/CheckDesign.lean must accept sound files and reject damaged copies of them. The files come from the simulated surveys of checks/design_certificate.py.
Without an argument both metrics; with auroc or ap one of them."""
import importlib.util, os, sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from multiprocessing import Pool
from design_run import lean
spec = importlib.util.spec_from_file_location('sim', 'checks/design_certificate.py'); sim = importlib.util.module_from_spec(spec); spec.loader.exec_module(sim)
DIR = 'data/certificates/damaged_design_'
if __name__ == '__main__':
    t0 = time.time(); os.makedirs('data/certificates', exist_ok=True); jobs = []
    for tag in sys.argv[1:] or ['auroc', 'ap']:
        base = DIR + tag; r = sim.problem((0, tag, 100), base); assert r[2] is not None; p, s = [open(f'{base}_{x}.txt').read().split('\n') for x in ('plan', 'sample')]; h = p[0].split(); K, C, m, top = int(h[1]), int(h[4]), int(h[14]), int(h[5]); ap = tag == 'ap'; pairs = K * (K - 1); k0 = 2 + (24 if ap else 0); sq = k0 + pairs + 2 * K + (24 * K if ap else 0); print(tag, K, 'groups,', m, 'squares', flush=True)
        def copy(name, pl=None, sa=None): b = f'{base}_{name}'; open(b + '_plan.txt', 'w').write('\n'.join(pl or p)); open(b + '_sample.txt', 'w').write('\n'.join(sa or s)); jobs.append((b, False))
        def word(rows, i, j, f): x = rows[i].split(); x[j] = str(f(F(x[j]))); return rows[:i] + [' '.join(x)] + rows[i + 1:]
        jobs.append((base, True)); copy('bound_lower_by_a_hundredth', sa=word(s, 0, 0, lambda v: v - F(1, 100) / (F(h[11]) - F(h[10]))))
        i, at = 1 + K + 2, None                                    # the first household of the last class in use gets a weight above the cut
        for _ in range(C + 1): at = i if int(s[i]) else at; i += 1 + int(s[i])
        i = at; copy('weight_above_the_cut', sa=word(s, i + 1, 1, lambda v: v + 288 * top)); copy('household_missing', sa=s[:i + 1] + s[i + 2:])
        copy('squares_below_the_pair_function', pl=word(p, sq + m, m - 1, lambda v: F(0) if v > 0 else -F(10**16))); copy('square_table_changed', pl=word(p, sq, 0, lambda v: v / 2 if v.denominator == 1 and int(v) % 2 == 0 and v else v // 2 + 3)); copy('interval_too_likely_to_fail', pl=word(p, sq + m + 2 + K, 2, lambda v: F(2)))
        copy('factor_of_the_references_zero', sa=word(s, 1 + K + 1, 0, lambda v: F(0)))
        if ap: copy('flagged_share_too_large', pl=word(p, 2 + 5, 3, lambda v: min(v * 2, F(1)))); copy('coarse_table', pl=word(p, 0, 8, lambda v: F(10)))
        else: copy('a_tenth_of_the_error', pl=word(p, 0, 3, lambda v: v / 10)); copy('weights_off_by_a_fiftieth', pl=word(word(p, 0, 6, lambda v: F(1)), 0, 7, lambda v: F(50))); copy('range_too_small', pl=word(p, k0, 2, lambda v: v / 2))
    good = {}
    with Pool(4) as pool:
        for b, ok, text in pool.imap_unordered(lean, [j[0] for j in jobs], chunksize=1): good[b] = ok == dict(jobs)[b]; print('as expected' if good[b] else 'WRONG', '|', b.split('damaged_design_')[1], '|', text.split(' ')[-1] if text else '', flush=True)
    assert all(good.values()); print(f'{len(good)} files, all as expected; {time.time() - t0:.0f}s')
