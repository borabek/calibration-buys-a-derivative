"""The locked predictions of study S12 (study/prereg_fields.md) against the stored results. A prediction holds or fails, nothing is rounded."""
import json, os, sys
sys.path[:0] = ['checks', 'study']
from fields import facts
#        part                   loss, most, flips from .. to, sure at least, rtop at most
TABLE = {'uk force global':     (5, .002, 0, 1, 26, .001), 'uk force local':     (14, .005, 0, 1, 25, .001),
         'loans state global':  (3, .001, 0, 5, 21, .002), 'loans state local':  (8, .002, 1, 8, 18, .002),
         'loans lender global': (3, .001, 3, 14, 13, .003), 'loans lender local': (14, .03, 4, 16, 10, .003),
         'us state global':     (2, .0002, 0, 1, 26, .001), 'us state local':     (2, .0003, 0, 1, 26, .001)}
def predictions(f):
    out = []
    for t, (a, b, c, d, e, g) in TABLE.items():
        x = f[t]; out += [(f'{t}: a win more than 0.0002 above the best pair in at most {a} of 56', x['loss'] <= a, x['loss']), (f'{t}: no win more than {b} above the best pair', x['most'] <= b, x['most']), (f'{t}: factor 1.5 changes the order of {c} to {d} of 28 pairs of models', c <= x['flips'] <= d, x['flips']),
                         (f'{t}: factor 1.5 is certified harmless for at least {e} of 28', x['sure'] >= e, x['sure']), (f'{t}: the best model today is boosting', x['top'] == 'boosting', x['top']), (f'{t}: the best model today loses at most {g} within the factor 1.5', x['rtop'] <= g, x['rtop'])]
    h = {t: x['every'] for t, x in f.items()}; out += [('loans, states, local calibration: some model is ahead in every group and behind on a blend', h['loans state local'] >= 1, h['loans state local']), ('loans, lenders, local calibration: some model is ahead in every group and behind on a blend', h['loans lender local'] >= 1, h['loans lender local']),
        ('loans, lenders, local calibration: boosting is ahead of logistic-3 in every lender and behind on a blend', 'boosting > logistic-3' in f['loans lender local']['hidden'], str(f['loans lender local']['hidden'])), ('roads, all four parts: at most 5 such pairs together', sum(v for t, v in h.items() if t[:2] in ('uk', 'us')) <= 5, sum(v for t, v in h.items() if t[:2] in ('uk', 'us')))]
    return out
def main(kind='fields_'):
    f = {}
    for x in ('uk', 'loans', 'us'):
        n = f'results/{kind}{x}.json'
        if not os.path.exists(n): print(f'{n} is missing'); return 1
        for t, p in json.load(open(n))['parts'].items(): f[t] = facts(p)
    V = predictions(f)
    for i, (t, ok, x) in enumerate(V, 1): print(f"{i:>2} {'HOLDS' if ok else 'FAILS'}  {t}: {x if isinstance(x, (int, str)) else format(x, '.6f')}")
    print(f'{sum(v[1] for v in V)} of {len(V)} predictions hold'); r = f['loans state local']['every'] + f['loans lender local']['every']; print('claim of reversals on new years:', 'stays' if r else 'dropped'); return 0
if __name__ == '__main__': sys.exit(main(*sys.argv[1:]))
