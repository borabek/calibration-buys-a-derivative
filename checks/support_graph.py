"""Why two groups suffice: the graph of the corollary on maximisers, on the 51 groups of the states study (confirmation part of 2018, sample as population).
Two groups are joined if they may appear together in a maximiser. In general form: x = e_i - e_j gives x' M x <= 0 for M = sym(U - t P), t the best value.
A maximiser with three groups needs a triangle on which M is negative semidefinite across weights of sum zero."""
import itertools, json, sys
import numpy as np
sys.path.insert(0, 'study')
from blend_audit import pencil
def graph(M): d = np.diag(M); G = d[:, None] + d[None] - 2 * M <= 0; np.fill_diagonal(G, False); return G
def clique(G):
    best = 0; adj = [set(np.flatnonzero(r)) for r in G]
    def go(size, c, x):
        nonlocal best
        if not c and not x: best = max(best, size); return
        if size + len(c) <= best: return
        u = max(c | x, key=lambda q: len(adj[q] & c))
        for v in list(c - adj[u]): go(size + 1, c & adj[v], x & adj[v]); c = c - {v}; x = x | {v}
    go(0, set(range(len(G))), set()); return best
def triangles(M, G):
    n = both = 0
    for i, j, k in itertools.combinations(range(len(G)), 3):
        if G[i, j] and G[i, k] and G[j, k]:
            n += 1; B = np.array([[1, 0], [0, 1], [-1, -1.]]); S = B.T @ M[np.ix_((i, j, k), (i, j, k))] @ B; both += np.linalg.eigvalsh(S)[-1] <= 0
    return n, both
if __name__ == '__main__':
    out = []
    for cut in (50000, 200000):
        d = json.load(open(f'results/states_{cut}_confirmation.json')); p = np.array(d['prevalence'])
        for v, R in d['versions'].items():
            rows = []
            for r in R['pairs']:
                U, P = pencil(np.array(R['X'][r['A']]), np.array(R['X'][r['B']]), p); M = U - r['best'] * P; M = (M + M.T) / 2; G = graph(M); assert all(G[i, j] for i, j in itertools.combinations(np.flatnonzero(np.array(r['w']) > 1e-6), 2))
                n, both = triangles(M, G); rows.append((G.sum() / (51 * 50), clique(G), n, both, r['best2'] - r['best1'] > 1e-9))
            a = np.array(rows, float); mixed = a[a[:, 4] > 0]
            print(f'{cut} {v:<6}: share of joined pairs {np.median(a[:, 0]):.3f} (max {a[:, 0].max():.3f}), no triangle {int((a[:, 2] == 0).sum())} of 56, largest clique median {np.median(a[:, 1]):.0f} max {a[:, 1].max():.0f}, '
                  f'triangles left after the condition on three: median {np.median(a[:, 3]):.0f} of {np.median(a[:, 2]):.0f}; comparisons where two groups beat one: {len(mixed)}, of these without triangle {int((mixed[:, 2] == 0).sum())}', flush=True)
