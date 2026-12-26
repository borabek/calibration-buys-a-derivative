"""Not registered: (a) do the five fixed blends beat ALL 51 states in 2019? (b) the reversals with survey weights and household
errors; (c) how far the scores are off in the states of the reversals."""
import json, time
import numpy as np, pandas as pd
from scipy.stats import norm
from reversal_search import state_influence
from sampling_error import influence
from study_2019 import REVERSALS, holm
t = time.time(); H = pd.read_pickle('data/households_2019.pkl'); d = np.load('data/s2_2019_50000.npz'); o = np.argsort(d['state'], kind='stable'); y = d['y'][o].astype(int); states, g = np.unique(d['state'][o], return_inverse=True); K = 51; n = np.bincount(g); hh = H.hh.to_numpy()[o]; W = H.PWGTP.to_numpy()[o].astype(float); hs = np.zeros(hh.max() + 1, int); hs[hh] = g; nh = np.bincount(hs); pick = lambda f: d[f][o]; code = lambda f: np.unique(pick(f), return_inverse=True)[1]
def se(h): s = np.bincount(hh, h, len(hs)); return np.sqrt((np.bincount(hs, s * s, K) * nh / (nh - 1)).sum())
def winf(c, v):
    """weighted AUROC of a blend and the influence of each person; every state's weights are scaled to add to one"""
    q = (v / np.bincount(g, W))[g] * W; L = c.max() + 1; pos, neg = np.bincount(c, q * y, L), np.bincount(c, q * (1 - y), L); P, Q = pos.sum(), neg.sum(); below = np.cumsum(neg) - neg / 2; above = P - np.cumsum(pos) + pos / 2; a = pos @ below / (P * Q); h = q * (np.where(y == 1, below[c], above[c]) - a * np.where(y == 1, Q, P)) / (P * Q)
    m = np.bincount(g, h) / np.bincount(g, W); return a, h - m[g] * W
out = {}; J = json.load(open('results/study_2019.json')); P = {(x['A'], x['B']): x['w'] for x in json.load(open('results/states_50000_discovery.json'))['versions']['global']['pairs']}; ga = state_influence(pick('naive-bayes|global'), y, g); q1 = []
for r in J['blends']:
    v = np.where(np.array(P[r['A'], r['B']]) < 1e-6, 0, P[r['A'], r['B']]); v /= v.sum(); (a, ha), (b, hb) = influence(code(r['A'] + '|global'), y, g, n, v), influence(code(r['B'] + '|global'), y, g, n, v); gb = state_influence(pick(r['B'] + '|global'), y, g); al = gb[0] - ga[0]; e = b - a - al; s = np.array([se(hb - ha - np.where(g == i, gb[1] - ga[1], 0)) for i in range(K)]); z = e / s
    q1.append(dict(B=r['B'], blend=float(b - a), best_of_51=float(al.max()), extra=float(e.min()), lower95=float((e - 1.645 * s).min()), z=float(z.min()), p=float(norm.sf(z.min()))))
for r, h in zip(q1, holm([r['p'] for r in q1])): r['holm'] = float(h); print(r)
q2 = []
for A, B, w in REVERSALS:
    v = np.array([w.get(int(s), 0.) for s in states]); (a, ha), (b, hb) = winf(code(A), v), winf(code(B), v); z = []
    for i in range(K): e = np.eye(K)[i]; (x, hx), (u, hu) = winf(code(A), e), winf(code(B), e); z.append((x - u) / se(hx - hu))
    q2.append(dict(A=A, B=B, weighted_blend=float(b - a), z_blend=float((b - a) / se(hb - ha)), z_states=float(min(z)), p=float(max(norm.sf((b - a) / se(hb - ha)), norm.sf(min(z)))))) 
for r, h in zip(q2, holm([r['p'] for r in q2])): r['holm'] = float(h); print(r)
for f in ('logistic-3|global', 'logistic-2|local', 'boosting-3|global', 'logistic-3|local'): print(f, 'mean score minus share above 50,000:', {k: round(float(pick(f)[g == list(states).index(s)].mean() - y[g == list(states).index(s)].mean()), 3) for k, s in (('DC', 11), ('SD', 46), ('MS', 28))})
print('share above 50,000', {k: round(float(y[g == list(states).index(s)].mean()), 3) for k, s in (('DC', 11), ('SD', 46), ('MS', 28))}); json.dump(dict(blends_all_51=q1, weighted_reversals=q2), open('results/check_2019_more.json', 'w'), indent=1); print(f'{time.time() - t:.0f}s')
