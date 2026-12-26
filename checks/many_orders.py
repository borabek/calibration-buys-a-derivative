"""Many unrelated orders: the proof of the theorem as a program.

The interval has J zones.  In zone z the distribution functions of the groups increase along a list of their own
and differ by at most p_z.  Theorem: some blend of k groups is within 7 sum p_z^2 / k^2 of the population.
The program moves the fractional parts of K w along cheap directions, phase by phase, as in the proof.  It stops
with an error if one of the inequalities of the proof fails, or if the blend has more than k groups.
"""
import numpy as np
from multiprocessing import Pool
def descend(F, l, zone, orders, p, w, K, E):
    n = len(w); y = K*w; base = np.floor(y+1e-12); y = y-base; y[np.abs(y)<1e-12] = 0; w0 = y.copy(); Q = (p**2).sum(); tot = 0
    q = lambda y: float(l @ ((y-w0) @ F)**2)
    while (A := np.flatnonzero((y > 0) & (y < 1))).size > E:
        N = len(A); h = y*(1-y); H = h.sum(); mu = 4*H*Q/(N-4)/p**2; cons = [np.ones(n)]; c = np.zeros((n, len(l)))
        for j, o in enumerate(orders):
            end = np.cumsum(h[o]); st = end-h[o]; r = max(1, int(np.ceil(H/mu[j]-1e-9))); th = np.zeros((r, n))
            for a in range(r): th[a, o] = np.clip(np.minimum(end, (a+1)*mu[j])-np.maximum(st, a*mu[j]), 0, None)/np.where(h[o] > 0, h[o], 1)
            cons += list(th[1:])
            for s in np.flatnonzero(zone == j):
                f = F[:, s]; b = [(f[th[a] > 0].max()+f[th[a] > 0].min())/2 if (th[a] > 0).any() else 0 for a in range(r)]; c[:, s] = np.where(h > 0, f-np.array(b)@th, 0)
        W = np.array(cons); assert len(W) <= N/4+1e-9, (len(W), N); d = (c**2)@l; e0 = d@h; assert e0 <= max(p**2*mu)/4+1e-9
        g0 = q(y)+2*e0; G = lambda y: q(y)+2*float(d@(y*(1-y))); start = q(y); end_ = max(E, N//2)
        while (B := np.flatnonzero((y > 0) & (y < 1))).size > end_:
            _, sv, V = np.linalg.svd(W[:, B]); rk = int((sv > 1e-10).sum()); V = V[rk:]; M = (F[B]*l)@F[B].T-2*np.diag(d[B]); ev, U = np.linalg.eigh(V@M@V.T); assert ev[0] <= 1e-9, ev[0]
            u = np.zeros(n); u[B] = V.T@U[:, 0]; grad = 2*((y-w0)@F*l)@F.T+2*d*(1-2*y)
            if grad@u > 0: u = -u
            t = min(min((1-y[B][u[B] > 1e-12])/u[B][u[B] > 1e-12], default=9), min(-y[B][u[B] < -1e-12]/u[B][u[B] < -1e-12], default=9)); g = G(y); y = y+t*u; y[y < 1e-10] = 0; y[y > 1-1e-10] = 1; assert G(y) <= g+1e-8
        assert q(y) <= start+2*e0+1e-7; tot += 2*e0
    v = (y+base)/K; return q(y)/K**2, (v > 0).sum(), tot/K**2/Q
def one(seed):
    r = np.random.default_rng(seed); J = int(r.integers(2, 13)); n = int(r.integers(60, 260)); k = int(r.integers(29, 50)); p = r.dirichlet(np.ones(J)*3); w = r.dirichlet(np.ones(n)*r.choice([.5, 3, 50])); orders = [r.permutation(n) for _ in range(J)]; m = 12
    zone = np.repeat(np.arange(J), m); F = np.zeros((n, J*m))
    for s, j in enumerate(zone): f = np.sort(r.random(n)) if r.random() < .3 else (np.arange(n) >= r.integers(n)).astype(float); f = (f-f.min())/max(f.max()-f.min(), 1e-9)*p[j]; F[orders[j], s] = f
    l = r.dirichlet(np.ones(J*m)*r.choice([.1, 1])); E = k//6+2; K = k+1-E; e, sup, c = descend(F, l, zone, orders, p, w, K, E); Q = (p**2).sum(); assert sup <= k and e <= 7*Q/k**2; return e*k*k/Q, c*k*k
if __name__ == '__main__':
    with Pool(4) as P: R = np.array(P.map(one, range(200), chunksize=1))
    assert R[:, 0].max() <= 7 and R[:, 1].max() <= 7
    print(f'{len(R)} families: k^2 distance / sum p^2 at most {R[:, 0].max():.3f}, the phases allow at most {R[:, 1].max():.2f}, the theorem 7')
