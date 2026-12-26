"""Tables and the figure of shifts.tex from the stored results of study S12. Writes results/shift_tables.txt, whose lines are used word for word in shifts.tex (tested by checks/ledger.py)."""
import json, sys
sys.path[:0] = ['checks', 'study']
from fields import facts, MODELS
NAMES = {'uk force global': 'Roads, GB & global', 'uk force local': 'Roads, GB & local', 'us state global': 'Roads, US & global', 'us state local': 'Roads, US & local', 'loans state global': 'Loans, states & global', 'loans state local': 'Loans, states & local', 'loans lender global': 'Loans, lenders & global', 'loans lender local': 'Loans, lenders & local'}
def main():
    P = {}
    for f in ('uk', 'us', 'loans'): P.update(json.load(open(f'results/fields_{f}.json'))['parts'])
    L = ['% parts']
    for t in NAMES:
        p = P[t]; a = p['auc']; L.append(f"{NAMES[t]} & {p['groups']} & {p['people']:,} & {min(a.values()):.3f}--{max(a.values()):.3f} & {sum(p['error'].values()) / len(MODELS):.3f}\\\\".replace(',', '{,}').replace('Roads{,}', 'Roads,').replace('Loans{,}', 'Loans,'))
    L.append('% shifts')
    for t in NAMES: f = facts(P[t]); L.append(f"{NAMES[t]} & {f['flips']} & {f['sure']} & {28 - f['flips'] - f['sure']} & {f['move']:.4f} & {f['gap']:.4f} & {f['top']} & {f['rtop']:.4f}\\\\")
    L.append('% all blends')
    for t in NAMES: f = facts(P[t]); L.append(f"{NAMES[t]} & {f['loss']} & {f['most']:.4f} & {f['every']}\\\\")
    L.append('% figure')
    for k in ('uk', 'us', 'loans'):
        pts = [(-r['today'], -r['near']) for t in NAMES if t.startswith(k) for r in P[t]['runs'] if r['today'] < 0]; L.append(' '.join(f'({x:.4f},{y:.4f})' for x, y in sorted(pts)))
    A = [r for p in P.values() for r in p['runs'] if r['today'] < 0]; L += ['% totals', f"{len(A)} pairs, {sum(r['near_up'] < 0 for r in A)} certified, {sum(r['near'] > 1e-6 for r in A)} change, free groups at most {max(r['free'] for r in A)}"]
    for lim in (.005, .01, .02): L.append(f"lead at least {lim}: {sum(-r['today'] >= lim for r in A)} pairs, {sum(-r['today'] >= lim and r['near'] > 1e-6 for r in A)} change")
    big = max((-r['today'] for r in A if r['near'] > 1e-6)); L.append(f'largest lead that can be lost {big:.4f}')
    with open('results/shift_tables.txt', 'w') as f: f.write('\n'.join(L) + '\n')
    print('\n'.join(x[:230] for x in L))
if __name__ == '__main__': main()
