"""What the method of matching levels can give. U_k is the value of the game in which the auditor picks k - 1 levels and the other side a law for u in [0, 1]; the payoff is (u - c)(d - u) for the
neighbouring levels c <= u <= d, where 0 and 1 count as levels. The proof of the general bound gives a loss of at most 2 U_k at outcome rate 1/2. The uniform law shows k^2 U_k >= 1/6, and the law on 1/4 and 3/4 shows 4 U_2 = 1/4.
Values on a grid, by linear programming with the best levels from dynamic programming: lower and upper end agree on the grid."""
import numpy as np, sys, time
from scipy.optimize import linprog
def best_levels(mu,u,k):
    g=len(u)-1; m0,m1,m2=[np.r_[0,np.cumsum(mu*u**j)] for j in (0,1,2)]
    # cost of cell [a,b] : sum mu (u-a)(b-u), points at ends cost 0
    A,B=np.meshgrid(np.arange(g+1),np.arange(g+1),indexing='ij'); s=lambda M:M[B+1]-M[A]
    C=np.where(B>A,-s(m2)+(u[A]+u[B])*s(m1)-u[A]*u[B]*s(m0),np.inf); f=C[0]; back=[]
    for _ in range(k-1): T=f[:,None]+C; b=T.argmin(0); back.append(b); f=T[b,np.arange(g+1)]
    i=g; L=[]
    for b in back[::-1]: i=int(b[i]); L.append(i)
    return f[g],L[::-1]
def solve(k,g,T=50):
    u=np.linspace(0,1,g+1); R=[]; S=set(); mu=np.ones(g+1)/(g+1); lo=0; hi=1; t=time.time()
    def add(L):
        if tuple(L) in S: return False
        S.add(tuple(L)); l=np.r_[0,u[L],1]; j=np.clip(np.searchsorted(l,u,side='right')-1,0,k-1); R.append((u-l[j])*(l[j+1]-u)); return True
    for th in np.linspace(0,1,9): add(sorted({min(max(int(round(g*(j+th)/(k))),1),g-1) for j in range(k-1)}) if len({min(max(int(round(g*(j+th)/(k))),1),g-1) for j in range(k-1)})==k-1 else list(range(1,k)))
    while time.time()-t<T:
        r=linprog(np.r_[np.zeros(g+1),-1],A_ub=np.c_[-np.array(R),np.ones(len(R))],b_ub=np.zeros(len(R)),A_eq=np.r_[np.ones(g+1),0][None],b_eq=[1],bounds=[(0,None)]*(g+1)+[(None,None)],method='highs'); hi=-r.fun; new=r.x[:-1]
        for m in (new,.5*new+.5*mu):
            v,L=best_levels(m,u,k); lo=max(lo,v); add(L)
        mu=.5*mu+.5*new
        if hi-lo<1e-6/k**2: break
    return lo,hi,len(R),r.x[:-1]
def one(a): return (*a, *solve(*a, 25)[:2])
if __name__ == '__main__':
    from multiprocessing import Pool
    with Pool(4) as pool: R = pool.map(one, [(2, 100), (3, 60), (4, 60), (6, 60), (9, 72)], chunksize=1)
    for k, g, lo, hi in R:
        old = min(1 / 4, k * k / 6 / (k - 1) ** 2); print(f'k={k}, grid {g}: k^2 U_k = {hi * k * k:.4f} (gap {(hi - lo) * k * k:.0e}), closed form used in the paper {old:.4f}, uniform law {1 / 6:.4f}'); assert hi - lo < 1e-5 / k ** 2 and 1 / 6 <= hi * k * k <= old + 1e-9
