"""lean/CheckDraws.lean must accept sound files and reject damaged copies of them. Data: the states with at least 50,000 households in 2019.
Without an argument both metrics; with auroc or ap one of them."""
import os, sys, time; sys.path.insert(0, 'study')
from fractions import Fraction as F
from multiprocessing import Pool
import robust_certificate as rc
from robust_run import lean
DIR = 'data/certificates/damaged_'
def make(m): return rc.run('2019', m, 'large:50000', folder=DIR)
if __name__ == '__main__':
    t0 = time.time(); os.makedirs('data/certificates', exist_ok=True); jobs = []
    with Pool(2) as pool: R = pool.map(make, sys.argv[1:] or ['auroc', 'ap'])
    for r in R:
        print(r['metric'], r['groups'], 'groups', r['households'], 'households, bound', r['bound'], r['note'], flush=True); assert r['file']; p, s = [open(f"{r['file']}_{x}.txt").read().split('\n') for x in ('plan', 'sample')]; K, C = int(p[0].split()[1]), int(p[0].split()[4]); ap = r['metric'] == 'ap'; k0 = 2 + (24 if ap else 0); tag = r['metric']
        def copy(name, pl=None, sa=None): b = f'{DIR}{tag}_{name}'; open(b + '_plan.txt', 'w').write('\n'.join(pl or p)); open(b + '_sample.txt', 'w').write('\n'.join(sa or s)); jobs.append((b, False))
        def word(rows, i, j, f): x = rows[i].split(); x[j] = str(f(F(x[j]))); return rows[:i] + [' '.join(x)] + rows[i + 1:]
        jobs.append((r['file'], True)); copy('bound_lower_by_a_hundredth', sa=word(s, 0, 0, lambda v: v - F(1, 100) / (F(p[0].split()[11]) - F(p[0].split()[10]))))
        # the first household of the last class gets a weight above the cut
        i = 1 + K + 1
        for _ in range(C): i += 1 + int(s[i])
        assert int(s[i]) > 0; copy('weight_above_the_cut', sa=word(s, i + 1, 1, lambda v: v + 288 * 1000)); copy('household_removed', sa=s[:i + 1] + s[i + 2:])
        if not ap: copy('a_tenth_of_the_error', pl=word(p, 0, 3, lambda v: v / 10)); copy('weights_off_by_a_fiftieth', pl=word(word(p, 0, 6, lambda v: F(1)), 0, 7, lambda v: F(50))); copy('range_too_small', pl=word(p, k0, 2, lambda v: v / 2))
        else: copy('flagged_share_too_large', pl=word(p, 2 + 5, 3, lambda v: min(v * 2, F(1)))); copy('other_reference', pl=word(p, 2 + 5, 1, lambda v: v / 2)); copy('coarse_table', pl=word(p, 0, 8, lambda v: F(10)))
    good = {}
    with Pool(3) as pool:
        for b, ok, text in pool.imap_unordered(lean, [j[0] for j in jobs], chunksize=1): good[b] = ok == dict(jobs)[b]; print('as expected' if good[b] else 'WRONG', '|', b.split('damaged_')[1], '|', text.split(' ')[-1] if text else '', flush=True)
    assert all(good.values()); print(f'{len(good)} files, all as expected; {time.time() - t0:.0f}s')
