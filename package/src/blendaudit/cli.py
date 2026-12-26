"""Does the better risk score stay better when the mix of groups changes?

  blendaudit people.csv --group region --outcome sick --scores score_a score_b
  blendaudit --example            the same on a small made-up file that comes with the program
  blendaudit --page page.html     writes the web page, which calculates in the browser

The file has one row per person. The outcome is 0 or 1, and a higher score means a higher risk. In every blend each group keeps its share of the file up to
the factor, here 1.5. Another choice: --limits limits.csv with the columns group, low, high. All statements are about the rows in the file."""
import argparse, csv, json, os, shutil, sys
import numpy as np
from .core import compare
HERE = os.path.dirname(os.path.abspath(__file__))


def table(path, need):
    with open(path, newline='', encoding='utf-8-sig') as f:
        rows = csv.DictReader(f); gone = [c for c in need if c not in (rows.fieldnames or [])]
        if gone: sys.exit(f'column not found in {path}: {", ".join(gone)}. The file has: {", ".join(rows.fieldnames or [])}')
        out = [[r[c] for c in need] for r in rows]
    if not out: sys.exit(f'{path} has no rows')
    return out


def number(x, where):
    try: return float(x)
    except (TypeError, ValueError): sys.exit(f'{where}: not a number: {x!r}')


def blend(r, key, names, w):
    """the groups whose share changes most"""
    v = r[key]; o = sorted(range(len(v)), key=lambda i: -abs(v[i] - w[i]))[:4]
    return ', '.join(f'{names[i]} {w[i]:.3f} -> {v[i]:.3f}' for i in o if abs(v[i] - w[i]) > 5e-4)


def report(R, factor, limits):
    f = lambda x: f'{x:+.5f}'; best = max(R['auroc'], key=R['auroc'].get); lines = [f"{R['people']} people, {len(R['groups'])} groups", 'AUROC on the file: ' + ', '.join(f'{m} {a:.4f}' for m, a in sorted(R['auroc'].items(), key=lambda x: -x[1])),
        f"\nAllowed blends: {'your limits' if limits else f'every group keeps its share up to a factor {factor:g}'} (total movement {R['movement']:.2f})"]
    for r in R['runs']:
        if r['today'] > 0 or (r['today'] == 0 and r['A'] > r['B']): continue
        verdict = 'stays ahead, proved' if r['near_bound'] <= 0 else 'can fall behind' if r['near'] > 1e-9 else 'not decided'
        lines.append(f"  {r['A']} is ahead of {r['B']} by {-r['today'] + 0:.5f} and {verdict}. Largest lead of {r['B']}: found {f(r['near'])}, proved at most {f(r['near_bound'])}" + (f". Blend: {blend(r, 'near_blend', R['groups'], R['share'])}" if r['near'] > 1e-9 else ''))
        if 'all' in r: lines.append(f"    on all blends: found {f(r['all'])}, proved at most {f(r['all_bound'])}" + (f"; {r['B']} is ahead in no single group" if r['groups_won'] == 0 and r['all'] > 1e-9 else ''))
    lines.append('\nLargest loss against the best other score on an allowed blend (found, proved at most):')
    lines += [f"  {m:<20} {a:.5f}  {b:.5f}{'   best on the file' if m == best else ''}" for m, (a, b) in sorted(R['regret'].items(), key=lambda x: x[1])]
    return '\n'.join(lines)


def main(argv=None):
    p = argparse.ArgumentParser(prog='blendaudit', description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument('file', nargs='?'); p.add_argument('--group'); p.add_argument('--outcome'); p.add_argument('--scores', nargs='+')
    p.add_argument('--factor', type=float, default=1.5); p.add_argument('--limits'); p.add_argument('--out', help='write all numbers and blends to this file'); p.add_argument('--no-all', action='store_true', help='leave out the audit of all blends'); p.add_argument('--example', action='store_true'); p.add_argument('--page')
    o = p.parse_args(argv)
    if o.page:
        if os.path.exists(o.page): sys.exit(f'{o.page} exists already')
        shutil.copyfile(os.path.join(HERE, 'page.html'), o.page); print(f'wrote {o.page}, open it in a browser'); return
    if o.example: o.file, o.group, o.outcome, o.scores = os.path.join(HERE, 'example.csv'), 'region', 'sick', ['score_a', 'score_b', 'score_c']
    if not (o.file and o.group and o.outcome and o.scores): p.error('needed: a file, --group, --outcome and --scores (or --example)')
    if len(set(o.scores)) < 2: p.error('name at least two different scores')
    if not o.factor >= 1: p.error('the factor must be at least 1')
    rows = table(o.file, [o.group, o.outcome, *o.scores]); y = np.array([number(r[1], f'row {i}, outcome') for i, r in enumerate(rows, 2)]); S = {m: np.array([number(r[2 + k], f'row {i}, {m}') for i, r in enumerate(rows, 2)]) for k, m in enumerate(o.scores)}
    limits = {r[0]: (number(r[1], o.limits), number(r[2], o.limits)) for r in table(o.limits, ['group', 'low', 'high'])} if o.limits else None
    try: R = compare(y, [r[0] for r in rows], S, o.factor, limits, not o.no_all)
    except ValueError as e: sys.exit(str(e))
    print(report(R, o.factor, limits))
    if o.out:
        with open(o.out, 'w') as f: json.dump(R, f, default=lambda x: x.tolist())
        print(f'\nwrote {o.out}')
