"""The locked predictions of study S13 (study/prereg_ny_hosp.md) against the stored results. A prediction holds or fails, nothing is rounded."""
import json, os, sys
sys.path[:0] = ['checks', 'study']
from fields import facts
TOP = ('forest', 'boosting')
#        part                  loss, most, flips from .. to, sure at least, rtop at most
TABLE = {'ny hospital global': (5, .002, 1, 8, 19, .002), 'ny hospital local': (40, .004, 2, 10, 18, .003),
         'ny area global':     (2, .0005, 1, 8, 20, .002), 'ny area local':    (20, .005, 1, 8, 20, .002),
         'ny mdc global':      (12, .004, 1, 8, 20, .003), 'ny mdc local':     (16, .005, 1, 8, 20, .002)}
def predictions(f):
    out = []
    for t, (a, b, c, d, e, g) in TABLE.items():
        x = f[t]; out += [(f'{t}: a win more than 0.0002 above the best pair in at most {a} of 56', x['loss'] <= a, x['loss']), (f'{t}: no win more than {b} above the best pair', x['most'] <= b, x['most']), (f'{t}: factor 1.5 changes the order of {c} to {d} of 28 pairs of models', c <= x['flips'] <= d, x['flips']),
                         (f'{t}: factor 1.5 is certified harmless for at least {e} of 28', x['sure'] >= e, x['sure']), (f'{t}: the best model today is forest or boosting', x['top'] in TOP, x['top']), (f'{t}: the best model today loses at most {g} within the factor 1.5', x['rtop'] <= g, x['rtop'])]
    h = {t: x['every'] for t, x in f.items()}
    out += [('hospitals, local calibration: at least 5 pairs of models in which one is ahead in every hospital and behind on a blend', h['ny hospital local'] >= 5, h['ny hospital local']),
            ('hospitals, calibration for the whole state: at least 1 such pair', h['ny hospital global'] >= 1, h['ny hospital global']),
            ('hospitals, local calibration: boosting is ahead of logistic-3 in every hospital and behind on a blend', 'boosting > logistic-3' in f['ny hospital local']['hidden'], str(f['ny hospital local']['hidden'])),
            ('service areas, both versions: no such pair', h['ny area global'] + h['ny area local'] == 0, h['ny area global'] + h['ny area local']),
            ('every part: the certified bound is within 0.03 of the best blend found', max(x['gap'] for x in f.values()) <= .03, max(x['gap'] for x in f.values())),
            ('the safest model within the factor 1.5 is forest in at least 4 of the 6 parts', sum(x['safest'] == 'forest' for x in f.values()) >= 4, sum(x['safest'] == 'forest' for x in f.values()))]
    return out
def main(name='results/ny_hosp.json'):
    if not os.path.exists(name): print(f'{name} is missing'); return 1
    f = {t: facts(p) for t, p in json.load(open(name))['parts'].items()}; V = predictions(f)
    for i, (t, ok, x) in enumerate(V, 1): print(f"{i:>2} {'HOLDS' if ok else 'FAILS'}  {t}: {x if isinstance(x, (int, str)) else format(x, '.6f')}")
    print(f'{sum(v[1] for v in V)} of {len(V)} predictions hold'); r = f['ny hospital local']['every'] >= 5 or f['ny hospital global']['every'] >= 1; print('claim of reversals between hospitals on new years:', 'stays' if r else 'dropped'); return 0
if __name__ == '__main__': sys.exit(main(*sys.argv[1:]))
