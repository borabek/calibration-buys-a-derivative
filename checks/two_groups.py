"""Two groups: the bound for pairs, on random families, by hill climbing and on points.

Draw the pair (g,h) with density 1 - Re(u_g conj u_h) / (1+t)^2 with respect to independent draws from w. Here u_g is the first
Fourier coefficient of the law of group g minus its mean over w, and t is the size of this mean. The theorem: the mean of
Var((F_g + F_h)/2 - F_w) is at most 1/24 - 1/(12 pi^2). All integrals are exact, since the functions are steps.
"""
import numpy as np, time
from multiprocessing import Pool
B=1/24-1/(12*np.pi**2)
def soft(a): e=np.exp(a-a.max(-1,keepdims=True)); return e/e.sum(-1,keepdims=True)
def parts(M,pos,w):                       # atoms at pos (sorted), exact integrals
    l=np.diff(np.r_[pos,1+pos[0]]); F=np.cumsum(M,1); X=F-w@F; X=X-(X@l)[:,None]; K=(X*l)@X.T
    z=M@np.exp(-2j*np.pi*pos); om=w@z; x=z-om; d=1-np.real(x[:,None]*x.conj()[None])/(1+abs(om))**2; J=w[:,None]*w*d
    return K,J,d,abs(om)
def val(M,pos,w):
    K,J,d,t=parts(M,pos,w); assert d.min()>-1e-12 and abs(J.sum(1)-w).max()<1e-12
    Dg=np.diag(K); C=(Dg[:,None]+Dg+2*K)/4; return (J*C).sum(), C.min()
def run(seed):
    r=np.random.default_rng(seed); t0=time.time(); top=0; topmin=0; n=0
    while time.time()-t0<25:
        N=int(r.integers(2,12)); P=int(r.integers(2,14)); A=np.log(r.dirichlet(np.full(P,r.choice([.05,.3,1])),N)+1e-9); p=r.random(P); W=r.normal(size=N); cur=0
        obj=seed%2
        for it in range(400):
            s=r.choice([.02,.1,.5]); a,q,u=A+s*r.normal(size=A.shape)*(r.random(A.shape)<.3)*4,(p+s*.3*r.normal(size=P))%1,W+s*r.normal(size=N)
            v=val(soft(a),np.sort(q),soft(u)); n+=1; top=max(top,v[0]); topmin=max(topmin,v[1]); assert v[0]<=B+1e-12
            if v[obj]>cur: cur=v[obj]; A,p,W=a,np.sort(q),u
    return n,top,topmin
if __name__=='__main__':
    with Pool(4) as P: R=P.map(run,range(4))
    print(f"{sum(x[0] for x in R)} families: mean over the draws at most {max(x[1] for x in R) / B:.3f} of the bound, best pair at most {48 * max(x[2] for x in R):.3f} / 48")
    for t in (0, 1/3, .5):                     # points with density 1 + 2 t cos on the circle
        n=720; pos=np.arange(n)/n; w=np.maximum(1+2*t*np.cos(2*np.pi*pos),0); w/=w.sum(); q=val(np.eye(n),pos,w)[0]/B; assert q<=1; print(f'points, t = {t:.2f}: {q:.4f} of the bound')
    print('the bound for pairs holds')
