"""Looked at after the fact. Does the spread between groups explain why pairs are enough? For every comparison let r be the spread of model A between groups divided by that of model B
(mean over all pairs of groups of the curvature of the quadratic form of the AUROC, which is a squared distance of score laws when the scores are calibrated).
Compared with the share of triples in which three groups beat two. Part 2: the same after the direction of the outcome rate has been taken out. Part 3: the same share in a random model with Gaussian group laws and a given ratio r."""
import itertools, json, sys
import numpy as np
sys.path[:0] = ['study', 'checks']
from blend_audit import pencil
from triples import pair_best, margin, T, i, j, k
def spread(M): S = (M + M.T) / 2; d = np.diag(S); return (2 * S - d[:, None] - d[None])[np.triu_indices(len(S), 1)].mean()
def directions(M):
    """effective number of directions in which a model varies between groups: (sum of eigenvalues)^2 / sum of squares, of the centred form"""
    S = (M + M.T) / 2; n = len(S); C = np.eye(n) - 1 / n; e = np.linalg.eigvalsh(-C @ S @ C); return e.sum() ** 2 / (e ** 2).sum()
def shares(U, P):
    B = pair_best(U, P); t = np.maximum(np.maximum(B[i, j], B[i, k]), B[j, k]); d = np.diag((U + U.T) / 2) / np.diag(P)
    return (margin(U, P, t + 1e-9) < 0).mean(), (t > np.maximum(np.maximum(d[i], d[j]), d[k]) + 1e-9).mean()
def best(K, steps=4000, starts=12, rng=np.random.default_rng(0)):
    """number of groups in the best blend found for v'Kv, by replicator steps from many starts and pairwise exchange"""
    n = len(K); top, sup = -np.inf, 0; M = K - K.min() + 1e-9
    for s in range(starts):
        v = rng.dirichlet(np.ones(n))
        for _ in range(steps): g = M @ v; v = v * g / (v @ g)
        val = v @ K @ v
        if val > top + 1e-12: top, sup = val, int((v > 1e-4).sum())
    return sup
if __name__ == '__main__':
    R3, R, V, D = [], [], [], []
    for cut in (50000, 200000):
        d = json.load(open(f'results/states_{cut}_confirmation.json')); p = np.array(d['prevalence'])
        for v, W in d['versions'].items():
            for q in W['pairs']:
                XA, XB = np.array(W['X'][q['A']]), np.array(W['X'][q['B']]); U, P = pencil(XA, XB, p); P = (P + P.T) / 2
                a, b = (spread(p[:, None] * (1 - p[None]) * X) for X in (XA, XB)); R.append(a / b); R3.append(shares(U, P)); D.append([directions(p[:, None] * (1 - p[None]) * X) for X in (XA, XB)] + [directions(p[:, None] * (1 - p[None]) * (XB - XA))]); V.append((cut, v))
    R, R3 = np.array(R), np.array(R3); print(f'224 comparisons, r from {R.min():.2f} to {R.max():.2f}, median {np.median(R):.2f}')
    rank = lambda x: np.argsort(np.argsort(x)); print(f'rank correlation of r with the share of triples where three beat two: {np.corrcoef(rank(R), rank(R3[:, 0]))[0, 1]:.2f}, where two beat one: {np.corrcoef(rank(R), rank(R3[:, 1]))[0, 1]:.2f}')
    for lo, hi in ((0, .5), (.5, .8), (.8, 1), (1, 1.25), (1.25, 2), (2, 99)):
        m = (R >= lo) & (R < hi)
        if m.any(): print(f'  r in [{lo}, {hi}): {m.sum():3d} comparisons, two beat one in {R3[m, 1].mean():6.1%} of the triples, three beat two in {R3[m, 0].mean():6.2%} (max {R3[m, 0].max():.1%})')
    D = np.array(D); print(f'effective number of directions between the groups: one model {np.median(D[:, :2]):.2f} (from {D[:, :2].min():.2f} to {D[:, :2].max():.2f}), difference of two models {np.median(D[:, 2]):.2f}')
    for c in V[::56]: q = np.array([x == c for x in V]); print(f'  {c[0]} {c[1]}: one model {np.median(D[q, :2]):.2f}')
    print('the direction of the outcome rate taken out: r (smallest, largest), effective directions of B (median, smallest, largest), negative against positive part, rank correlations with the triples')
    for cut in (50000,200000):
        d=json.load(open(f'results/states_{cut}_confirmation.json')); p=np.array(d['prevalence']); n=len(p)
        Q=np.linalg.qr(np.c_[np.ones(n),p])[0]; C=np.eye(n)-Q@Q.T
        for v,W in d['versions'].items():
            r,m,neg,s3,s2=[],[],[],[],[]
            for q in W['pairs']:
                e=[]
                for X in (q['A'],q['B']):
                    X=np.array(W['X'][X]); M=p[:,None]*(1-p[None])*X; E=np.linalg.eigvalsh(-C@(M+M.T)/2@C); e.append(E)
                r.append(e[0].sum()/e[1].sum()); m.append(e[1].clip(0).sum()**2/(e[1].clip(0)**2).sum()); neg.append(-e[1].clip(None,0).sum()/e[1].clip(0).sum())
                U,P=pencil(np.array(W['X'][q['A']]),np.array(W['X'][q['B']]),p); a,b=shares(U,(P+P.T)/2); s3.append(a); s2.append(b)
            r,m,s3,s2=map(np.array,(r,m,s3,s2))
            print(cut,v,'r',r.min().round(2),r.max().round(2),'dirs',np.median(m).round(2),m.min().round(2),m.max().round(2),'neg share',np.median(neg).round(2),'corr r-three',np.corrcoef(rank(r),rank(s3))[0,1].round(2),'r-two',np.corrcoef(rank(r),rank(s2))[0,1].round(2))
            for lo,hi in((0,.5),(.5,.8),(.8,1.25),(1.25,2),(2,99)):
                k_=(r>=lo)&(r<hi)
                if k_.any(): print('   ',lo,hi,k_.sum(),'three',s3[k_].mean().round(4),'two',s2[k_].mean().round(3))
    print('random model: 51 groups, independent Gaussian fields in m directions (equal weights; m = 1.5 is two directions with weights 0.789 and 0.211), mean over 40 draws'); rng = np.random.default_rng(1)
    for m in (1, 1.5, 2, 5, 20):
        for r in (.25, .5, .8, 1, 1.25, 2):
            s3, s2, sup = [], [], []
            for _ in range(40):
                l = np.full(int(m), 1 / m) if m != 1.5 else np.array([.789, .211]); a, b = rng.normal(size=(51, len(l))) * np.sqrt(r * l), rng.normal(size=(51, len(l))) * np.sqrt(l); K = a @ a.T - b @ b.T; P = np.ones((51, 51)); h = 40.
                x = shares(K / h, P); s3.append(x[0]); s2.append(x[1]); sup.append(best(K))
            print(f'  m = {m:3}, r = {r:4.2f}: two beat one {np.mean(s2):6.1%}, three beat two {np.mean(s3):6.2%}, groups in the best blend: median {np.median(sup):.0f}, largest {max(sup)}', flush=True)
