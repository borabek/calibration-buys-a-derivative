"""Is the sampling error of the pair averages larger than for independent households? The survey publishes 80 replicate weights that reproduce
the error of its real design (systematic sampling, strata, weighting to population totals). For each pair of groups and both metrics this script compares
two standard errors of the pair average, both from the 2019 file: from the replicate weights, and from households as independent units, once with the unit law of
the whole group and once with its own law in every cell (state and PUMA). A ratio below one means that independence is the cautious assumption.
The pair function of average precision is the one that the 2019 data themselves suggest. The weights are not cut here, because the replicate weights belong to the full weights."""
import sys, time
import numpy as np, scipy.sparse as sp
import robust_certificate as rc
from fractions import Fraction as F
R = rc.R
if __name__ == '__main__':
    t0 = time.time(); x = np.load('data/robust_2019.npz'); rep = np.load('data/replicates_2019.npy', mmap_mode='r'); assert rep.shape[0] == len(x['w']) or rep.shape[1] == len(x['w']); hh, z, w = x['hh'], x['z'], x['w'].astype(float); first = np.unique(hh, return_index=True)[1]; inv = np.unique(hh, return_inverse=True)[1]
    V = np.asarray(rep if rep.shape[0] == len(w) else rep.T, dtype=np.float64); V = V[:, -80:]
    for sets in ('regions', 'divisions', 'large:20000'):
        look, K = rc.groups_of(sets); g = look[x['st']]; ok = g >= 0; code = g[ok] * 2 * R + z[ok]; M = sp.csr_matrix((np.ones(ok.sum()), (code, np.arange(ok.sum()))), shape=(K * 2 * R, ok.sum())); T = (M @ w[ok]).reshape(K, 2 * R); TR = (M @ V[ok]).reshape(K, 2 * R, 80); d = rc.open_data('2019', sets, 2026)
        gh, cell = look[x['st'][first]], x['cell'][first]; X = sp.csr_matrix((w, (inv, z)), shape=(len(first), 2 * R))
        for name in ('auroc', 'ap'):
            if name == 'auroc': k = rc.auroc_tables([F(0)])[0] / rc.DEN[name]
            else:
                d.pilot = rc.Sums(d, [0, 1, 2]); s = rc.slopes_for(d, .1, F(1, 20), F(0), K)
                if s is None: print(sets, name, 'no kernel'); continue
                k = rc.ap_tables(s[0], s[1], [F(0)])[0] / rc.DEN[name]
            tot = T.sum(1); f = T @ k; A = (f @ T.T) / np.outer(tot, tot); tr = TR.sum(1); Ar = np.einsum('gar,ab,hbr->ghr', TR, k, TR, optimize=True) / (tr[:, None] * tr[None]); se = np.sqrt(4 / 80 * ((Ar - A[..., None])**2).sum(-1)); size = np.asarray(X.sum(1)).ravel(); L = X @ f.T; own, cells = np.zeros((K, K)), np.zeros((K, K))
            for a in range(K):
                i = np.flatnonzero(gh == a); c = np.unique(cell[i], return_inverse=True)[1]; n = np.bincount(c)
                for b in range(K):
                    # linear part of the pair average in the households of group a against group b
                    u = (L[i, b] / tot[b] - A[a, b] * size[i]) / tot[a]; u = 2 * u if a == b else u; own[a, b] = (u**2).sum(); m = np.bincount(c, u) / n; cells[a, b] = ((u - m[c])**2).sum()
            one = lambda v: np.sqrt(np.where(np.eye(K) > 0, v, v + v.T)); i = np.triu_indices(K); r1, r2 = (se / one(own))[i], (se / one(cells))[i]; q = lambda r: f'median {np.median(r):.2f}, from {r.min():.2f} to {r.max():.2f}'
            print(f'{sets}, {name}, {len(r1)} pairs of groups: replicate error over the error for independent households with one law per group: {q(r1)}; with one law per cell: {q(r2)}; {time.time() - t0:.0f}s', flush=True)
