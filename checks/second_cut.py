"""The constant is below 1/3: cut the mean of a few random blends a second time.

A blend that matches B at equally spaced levels has one jump in every cell. Its squared distance is 1/6 on average, in units of 1/k^2.
The mean of N independent ones has distance 1/(6N) and N times too many groups. Matching it again at the same levels gives 1/6 in total.
Here the second cut is chosen after looking at the jumps. Part 1 computes the total for several ways in which the jumps of neighbouring cells can depend on each other.
Part 2 checks the inequality on real families: the blend that comes out has at most k groups and is as close as promised on average.
Part 3 tests each inequality of the proof on random cases, then the inequality that joins them, and works out the gain.
"""
import sys
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(3); bad = 0


def check(name, ok, text):
    global bad
    bad += not ok
    print(('ok    ' if ok else 'FAILED'), name, text)


def best_cut(mass, N, cells):
    """Least cost of cutting the levels 0..len(mass)-1 (in units 1/N) into the given number of cells, by a price for each cell. mass[i] is the length of the places at level i."""
    L = len(mass) - 1; W = min(4 * N, L); lo, hi = 0.0, 30.0; best = None
    A = np.concatenate([[0], np.cumsum(mass)]); B = np.concatenate([[0], np.cumsum(mass * np.arange(L + 1))]); C = np.concatenate([[0], np.cumsum(mass * np.arange(L + 1.0)**2)])
    for _ in range(26):
        price = (lo + hi) / 2; val = np.full(L + 1, np.inf); val[0] = 0; frm = np.zeros(L + 1, int)
        for e in range(1, L + 1):
            c = np.arange(max(0, e - W), e); a, b, s = A[e] - A[c + 1], B[e] - B[c + 1], C[e] - C[c + 1]
            t = val[c] + ((c + e) * b - c * e * a - s) / N**2 + price; i = t.argmin(); val[e] = t[i]; frm[e] = c[i]
        cuts = [L]
        while cuts[-1] > 0:
            cuts.append(frm[cuts[-1]])
        n = len(cuts) - 1; cost = val[L] - price * n
        if n <= cells:
            hi = price
            if best is None or cost < best[0]:
                best = (cost, cuts[::-1])
        else:
            lo = price
    return best


def phases(kind, K):
    u = rng.random()
    if kind == 'independent':
        return rng.random(K)
    if kind == 'equal':
        return np.full(K, u)
    if kind == 'alternating':
        return np.where(np.arange(K) % 2, 1 - u, u)
    if kind == 'half turn':
        return (u + np.arange(K) / 2) % 1
    if kind == 'rotation':
        return (u + np.arange(K) * .381966) % 1
    x = (u + np.cumsum(rng.normal(0, .15, K))) % 2  # reflected walk
    return np.minimum(x, 2 - x)


print('jumps in neighbouring cells      N = 2     N = 3     N = 5    (equal cuts: 0.1667)')
worst = 0
for kind in ('independent', 'equal', 'alternating', 'half turn', 'rotation', 'reflected walk'):
    row = []
    for N, K, runs in ((2, 400, 12), (3, 260, 10), (5, 150, 10)):
        tot = []
        for _ in range(runs):
            X = np.sort(np.array([phases(kind, K) for _ in range(N)]), 0)
            gaps = np.diff(np.concatenate([np.zeros((1, K)), X, np.ones((1, K))]), axis=0); mass = np.zeros(N * K + 1)
            for i in range(N + 1):
                mass[i:i + N * K:N][:K] += gaps[i]
            # distance of the mean from the straight line
            lev = np.arange(N + 1)[:, None] / N; e = np.concatenate([np.zeros((1, K)), X, np.ones((1, K))]); d = (((e[1:] - lev)**3 - (e[:-1] - lev)**3) / 3).sum() / K
            tot.append(d + best_cut(mass, N, K)[0] / K)
        row.append(np.mean(tot))
    worst = max(worst, min(row)); print(f'{kind:28s}' + ''.join(f'{r:10.4f}' for r in row))
check('below 1/6', worst < .165, f'the best of three N is at most {worst:.4f} for every kind')

# ---------------------------------------------------------------- part 2
def vertices(F, target, cuts, w):
    """A random extreme blend with the same values of F at the cuts, obtained from random costs; F is groups x places."""
    r = linprog(rng.normal(size=len(w)), A_eq=np.vstack([F[:, cuts].T, np.ones(len(w))]), b_eq=np.append(target[cuts], 1), method='highs-ds')
    return r.x if r.status == 0 else None


def walk(F, cuts, v):
    """Random extreme blend whose mean is v: move along random directions that keep the values at the cuts."""
    v = v.copy(); G = np.vstack([F[:, cuts].T, np.ones(len(v))])
    while True:
        s = np.flatnonzero(v > 1e-12); M = G[:, s]; _, sv, Vt = np.linalg.svd(M); r = (sv > 1e-9).sum()
        if r == len(s):
            return v
        d = rng.normal(size=len(s) - r) @ Vt[r:]; x = v[s]; up = np.min(np.where(d < -1e-14, -x / np.minimum(d, -1e-14), np.inf)); dn = np.min(np.where(d > 1e-14, x / np.maximum(d, 1e-14), np.inf))
        t = up if rng.random() < dn / (up + dn) else -dn; v[s] = np.maximum(x + t * d, 0); v[v < 1e-12] = 0


print('\nreal families, k = 12, places 0..599')
okc = True; oks = True
for kind in ('points', 'two atoms', 'three atoms'):
    k = 12; S = 600; n = 90; at = {'points': 1, 'two atoms': 2, 'three atoms': 3}[kind]; F = np.zeros((n, S))
    for g in range(n):
        p = rng.dirichlet(np.ones(at)); 
        for q in p:
            F[g, rng.integers(S):] += q
    w = np.full(n, 1 / n); f = w @ F; got = []; prom = []; one = []
    for _ in range(40):
        th = rng.random(); lev = (th + np.arange(k - 1)) / (k - 1); cuts = np.unique(np.searchsorted(f, lev)); cuts = cuts[cuts < S]
        def rows(fx, levels):  # one mixed value of F at every level, as in the proof
            out = []
            for l in levels:
                i = min(np.searchsorted(fx, l), S - 1); a = fx[i - 1] if i else 0; t = 0 if fx[i] - a < 1e-15 else min(1, max(0, (l - a) / (fx[i] - a))); out.append((1 - t) * (F[:, i - 1] if i else 0) + t * F[:, i])
            return np.array(out).T
        H = rows(f, lev); vs = [walk(H, np.arange(H.shape[1]), w) for _ in range(2)]; v = (vs[0] + vs[1]) / 2; fv = v @ F; base = ((fv - f)**2).mean(); one.append(((vs[0] @ F - f)**2).mean())
        # second cut on a grid of levels, with the levels of v
        M = 40 * (k - 1); idx = np.rint(fv * M).astype(int); mass = np.bincount(idx, minlength=M + 1) / S; _, c2 = best_cut(mass * 1.0, 40, k); lv = np.array(c2[1:-1]) / M
        c = np.concatenate([[0], lv, [1]]); j = np.clip(np.searchsorted(c, fv, side='right') - 1, 0, len(c) - 2); promise = base + ((fv - c[j]) * (c[j + 1] - fv)).mean()
        H2 = rows(fv, lv); u = walk(H2, np.arange(H2.shape[1]), v); okc &= (u > 0).sum() <= k and abs(u.sum() - 1) < 1e-9; got.append(((u @ F - f)**2).mean()); prom.append(promise)
    sc = (k - 1)**2; print(f'{kind:12s} first cut {sc * np.mean(one):.4f}, second cut {sc * np.mean(got):.4f}, promised {sc * np.mean(prom):.4f}'); oks &= np.mean(got) <= np.mean(prom) * 1.02
check('groups', okc, 'at most 12 groups in every blend'); check('distance', oks, 'not above the promise on average')
# ---------------------------------------------------------------- part 3: the inequalities of the proof on random cases
def q(x,lv):
    lv=np.array(lv,float); j=np.clip(np.searchsorted(lv,x,side='right')-1,0,len(lv)-2); return (x-lv[j])*(lv[j+1]-x)
def cell(n):  # random increasing function in [0,1] on n places, often nearly a jump
    t=rng.random()
    if t<.4: return (np.arange(n)>=rng.integers(0,n+1)).astype(float)
    if t<.7: return np.sort(rng.random(n))
    return np.sort(np.clip(rng.normal(rng.random(),2,n),0,1))
w3=w2=wl=1e9; idd=0
for _ in range(20000):
    n=rng.integers(1,9,3); mu=[rng.exponential(1,a)*rng.exponential(1) for a in n]; L=[m.sum() for m in mu]
    if rng.random()<.5:   # near the ideal pair
        e=rng.random()*.3
        f=[(1-e)*np.ones(n[0])+e*cell(n[0]),1+e*cell(n[1]),2+(1-e)+e*cell(n[2])]; g=[e*cell(n[0]),1+(1-e)+e*cell(n[1]),2+e*cell(n[2])]
    else: f=[i+cell(n[i]) for i in range(3)]; g=[i+cell(n[i]) for i in range(3)]
    H=[(a+b)/2 for a,b in zip(f,g)]
    old=sum((m*q(h,[0,1,2,3])).sum() for m,h in zip(mu,H)); new=sum((m*q(h,[0,.5,1.5,3])).sum() for m,h in zip(mu,H))
    X=[(m*(i+1-a)).sum() for i,(m,a) in enumerate(zip(mu,f))]; Xp=[(m*(i+1-a)).sum() for i,(m,a) in enumerate(zip(mu,g))]
    Y=[l-x for l,x in zip(L,X)]; Yp=[l-x for l,x in zip(L,Xp)]
    d=X[0]+Y[1]+X[2]+Yp[0]+Xp[1]+Yp[2]; p1,p2,q1,q2=Y[0]-X[1],Y[1]-X[2],Yp[0]-Xp[1],Yp[1]-Xp[2]
    idd=max(idd,abs(d-(3*X[0]+3*Yp[0]+2*(L[1]-L[0])+L[2]-L[1]+2*p1-p2-2*q1+q2)))
    w3=min(w3,old-new-((L[0]+L[1]-L[2])/4-1.25*d))
    de=rng.random()*.99
    hh,mm=[f[0],f[1]],mu[:2]
    o=sum((m*q(h,[0,1,2])).sum() for m,h in zip(mm,hh)); up=sum((m*q(h,[0,1+de,2])).sum() for m,h in zip(mm,hh)); dn=sum((m*q(h,[0,1-de,2])).sum() for m,h in zip(mm,hh))
    phi=p1
    w2=min(w2,de*phi+2*de*mu[1][f[1]<1+de].sum()-(up-o), -de*phi+2*de*mu[0][f[0]>1-de].sum()-(dn-o))
# eta-fraction with the smallest X: E[X;A] <= eta mu(U<eta)+E pi
for _ in range(8000):
    n=rng.integers(1,9); N=rng.integers(1,8); F=np.array([cell(n) for _ in range(N)]); P=rng.dirichlet(np.ones(N)); U=P@F; m=rng.exponential(1,n); eta=rng.random()/2
    X=(1-F)@m; pi=P@((F*(1-F))@m); o=X.argsort(); left=eta; s=0
    for i in o: t=min(left,P[i]); s+=t*X[i]; left-=t
    wl=min(wl,eta*m[U<eta].sum()+pi-s)
print()
check('moving one level', w2 > -1e-9, f'smallest slack {w2:.1e}'); check('three cells', w3 > -1e-9, f'smallest slack {w3:.1e}')
check('identity for the distance', idd < 1e-9, f'error {idd:.1e}'); check('early jumps', wl > -1e-9, f'smallest slack {wl:.1e}')
# the three ways in one inequality (gain_all in the Lean file CellGains), on random cases
eta, de = 1 / 50, 34e-7; K = 3 + 6 * eta + 24 * eta / de; slack = 1e9
for _ in range(20000):
    e, h, gap, E4, E1 = rng.random(), rng.random(), rng.exponential(1e-3), rng.random(), rng.random()
    blur = gap * rng.random(); bias = (4 * gap + 8 * de * E4) / de * rng.random()
    if eta**2 / 4 <= 3 * gap + 3 * eta**2 * E1 + 6 * eta * blur + 6 * eta * bias:
        slack = min(slack, K * gap + 48 * eta * E4 + 3 * eta**2 * E1 - eta**2 / 4)
check('three ways together', slack > -1e-12, f'smallest slack {slack:.1e}')
# mean over the shift of the levels: cost 1/6, edge(e) has mean 2e
low = (eta**2 / 4 - 48 * eta * 8 * de - 3 * eta**2 * 2 * eta) / K
check('gain', low > 1e-9 / 6, f'one sixth minus the lower bound of every blend of m + 3 groups is at least {low:.3e} > 1e-9/6')
sys.exit(1 if bad else 0)
