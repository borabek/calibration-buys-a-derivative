"""Study E2, step 3: compare the registered predictions with the results."""
import json, sys
import numpy as np
def load(outcome, part): return json.load(open(f'results/states_{outcome}_{part}.json'))
def table(r):
    for v, q in r['versions'].items():
        P = q['pairs']; h = lambda k: np.array([o['best'] - o[f'best{k}'] for o in P]); up = np.array([o['upper'] - o['best2'] for o in P])
        rev = [o for o in P if o['best1'] <= 0 and o['best'] > 1e-6]; cert = np.array([q['certificate'][o['B']] for o in P], float)
        print(f"  {v:6s} hidden(1) median {np.median(h(1)):.2e} max {h(1).max():.2e} | hidden(2) max {h(2).max():.2e}, certified max {up.max():.2e} | hidden(3) max {h(3).max():.2e} | reversals {len(rev)}")
        print(f"         certificate(k) k=2..8, median over pairs {' '.join('%.1e' % c for c in np.median(cert, 0)[1:])}; share below 1e-3 at k=4: {(cert[:, 3] < 1e-3).mean():.2f}")
        print(f"         calibration error by state: median over models and states {np.median([e for m in q['ece'].values() for e in m]):.4f}, worst {max(e for m in q['ece'].values() for e in m):.4f}; support sizes {np.bincount([o['support'] for o in P]).tolist()}")
        for o in sorted(rev, key=lambda o: -o['best'])[:6]: print(f"         A={o['A']} B={o['B']}: best single {o['best1']:+.4f}, best blend {o['best']:+.4f} on {o['support']} states")
def registered(r):
    L, G = r['versions']['local'], r['versions']['global']; c = np.array([L['certificate'][o['B']][3] for o in L['pairs']]); h2 = np.array([o['upper'] - o['best2'] for o in L['pairs']])
    m = {v: np.median([o['best'] - o['best1'] for o in q['pairs']]) for v, q in r['versions'].items()}
    print(f"  P1 share of pairs with certificate(4) < 1e-3: {(c < 1e-3).mean():.2f} (needs 0.80) ->", 'HOLDS' if (c < 1e-3).mean() >= .8 else 'FAILS')
    print(f"  P2 largest hidden(2), certified: {h2.max():.2e} (needs < 1e-3) ->", 'HOLDS' if h2.max() < 1e-3 else 'FAILS')
    m = {v: 0.0 if abs(x) < 1e-9 else x for v, x in m.items()}                       # rounding noise counts as zero
    print(f"  P3 median hidden(1): local {m['local']:.2e}, global {m['global']:.2e} ->", 'HOLDS' if m['local'] < m['global'] else 'FAILS (tie)' if m['local'] == m['global'] else 'FAILS')
def transfer(outcome):
    """evaluate the discovery blends on the confirmation part"""
    D, C = load(outcome, 'discovery'), load(outcome, 'confirmation'); p = np.array(C['prevalence']); Pm = np.outer(p, 1 - p)
    for v in ('global', 'local'):
        X = {m: np.array(x) for m, x in C['versions'][v]['X'].items()}; f = []
        for o in D['versions'][v]['pairs']:
            w = np.array(o['w']); dv = lambda w: w @ (X[o['B']] - X[o['A']]) @ w / (w @ Pm @ w); s = np.diag(X[o['B']] - X[o['A']]) / np.diag(Pm)
            f.append((o['best'] - o['best1'], dv(w) - w @ s))
        f = np.array(f); big = f[:, 0] > 1e-3
        print(f"  {v}: {big.sum()} of {len(f)} discovery blends beat the best single state by more than 1e-3; on confirmation data the blend beats the weighted mean of its own states in {(f[big, 1] > 0).sum()} of them")
if __name__ == '__main__':
    for outcome in (50000, 200000):
        for part in sys.argv[1:]:
            r = load(outcome, part); print(f"outcome > {outcome}, {part}: {len(r['states'])} states, n {min(r['n'])}..{max(r['n'])}, prevalence {min(r['prevalence']):.3f}..{max(r['prevalence']):.3f}"); table(r)
            if outcome == 50000: registered(r)
        if 'confirmation' in sys.argv[1:]: transfer(outcome)
