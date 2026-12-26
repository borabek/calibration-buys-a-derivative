"""Looked at after the fact. Is it the difference between single groups that keeps blends small?
Write the win on a blend as v'Uv / v'Pv, let d_i be the margin of group i and I_ij = U_ij / P_ij - (d_i + d_j) / 2 the interaction. For every comparison the same counts are made for
  data      as it is
  equal     every group gets the margin zero, the interaction stays
  shuffled  the margins are shuffled between the groups (5 times), the interaction stays
  shrunk    the margins are pulled to their mean by the share of their variance that is not sampling noise, estimated from the discovery and the confirmation half
  both      margins and interactions are both pulled in this way
  random    the margins stay, the interactions are shuffled between the pairs of groups (5 times)
  normal    margins and interactions are independent normal numbers with the same standard deviations (5 times)
  flat      margins zero, interactions independent normal numbers (5 times)
Part 1 counts triples. The same is repeated for the 20 states with the most people, where the noise is smaller.
Part 2 looks at the best blend of all groups (local search from many starts, a lower bound for the maximum) against the best pair (exact)."""
import json, sys
import numpy as np
sys.path[:0] = ['study', 'checks']
from blend_audit import pencil, search, pairs
from triples import pair_best
import triples, itertools
def shares(U, P):
    i, j, k = np.array(list(itertools.combinations(range(len(U)), 3))).T; triples.i, triples.j, triples.k = i, j, k
    B = pair_best(U, P); t = np.maximum(np.maximum(B[i, j], B[i, k]), B[j, k]); d = np.diag(U) / np.diag(P)
    return (triples.margin(U, P, t + 1e-9) < 0).mean(), (t > np.maximum(np.maximum(d[i], d[j]), d[k]) + 1e-9).mean()
def parts(W, q, p, g):
    U, P = pencil(*(np.array(W['X'][q[m]])[np.ix_(g, g)] for m in 'AB'), p[g]); d = np.diag(U) / np.diag(P); return U, P, d, U / P - (d[:, None] + d[None]) / 2
def build(d, I, P): return ((d[:, None] + d[None]) / 2 + I) * P
def mix(I, x):
    n = len(I); a, b = np.triu_indices(n, 1); J = np.zeros((n, n)); J[a, b] = x; return J + J.T
if __name__ == '__main__':
    rng = np.random.default_rng(0); names = ['data', 'equal', 'shuffled', 'shrunk', 'both', 'random', 'normal', 'flat']
    for keep in (51, 20):
      a, b = np.triu_indices(keep, 1); print(f'{keep} states', flush=True)
      for cut in (50000, 200000):
        D, E = (json.load(open(f'results/states_{cut}_{h}.json')) for h in ('confirmation', 'discovery')); p, pe = np.array(D['prevalence']), np.array(E['prevalence']); assert D['states'] == E['states']; big = np.sort(np.argsort(-np.array(D['n']))[:keep])
        for v, W in D['versions'].items():
            T, G, N, K, R, Z = {c: [] for c in names}, {c: [] for c in names}, {c: [] for c in names}, [], [], []
            for q in W['pairs']:
                U, P, d, I = parts(W, q, p, big); _, _, e, Ie = parts(E['versions'][v], q, pe, big); s = np.clip(np.cov(d, e)[0, 1] / d.var(ddof=1), 0, 1); K.append(s); R.append(d.std() / np.abs(I[a, b]).mean()); x = I[a, b]; z = np.clip(np.cov(x, Ie[a, b])[0, 1] / x.var(ddof=1), 0, 1); Z.append(z)
                case = {'data': [(d, I)], 'equal': [(0 * d, I)], 'shuffled': [(rng.permutation(d), I) for _ in range(5)], 'shrunk': [(d.mean() + s * (d - d.mean()), I)], 'both': [(d.mean() + s * (d - d.mean()), mix(I, x.mean() + z * (x - x.mean())))],
                        'random': [(d, mix(I, rng.permutation(x))) for _ in range(5)], 'normal': [(rng.normal(0, d.std(), len(d)), mix(I, rng.normal(0, x.std(), len(x)))) for _ in range(5)], 'flat': [(0 * d, mix(I, rng.normal(0, x.std(), len(x)))) for _ in range(5)]}
                for c, L in case.items():
                    T[c].append(np.mean([shares(build(f, J, P), P) for f, J in L], 0))
                    f, J = L[0]; V = build(f, J, P); top, w = search(V, P); two = pairs(V, P)[0]; G[c].append(max(top - two, 0)); N[c].append(int((w > 1e-4).sum()) if top - two > 1e-6 else 2)
            print(f'{cut} {v}: 56 comparisons, spread over mean interaction {np.median(R):.1f} in the median, share of the variance of the margins that is not noise {np.median(K):.2f} and of the interactions {np.median(Z):.2f}', flush=True)
            for c in names:
                t = np.array(T[c]); g = np.array(G[c]); n = np.array(N[c]); print(f'   {c:<9} three beat two in {t[:, 0].mean():6.2%} of the triples, two beat one in {t[:, 1].mean():5.1%} | best blend over best pair: median {np.median(g):.5f}, largest {g.max():.5f}, above 0.0002 in {(g > 2e-4).sum():2d} of 56, groups used {np.median(n):.0f} (at most {n.max()})', flush=True)
