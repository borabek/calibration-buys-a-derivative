"""Exact checks for the sparsity law. Standard library only, rational arithmetic.
T1  explicit k-sparse decomposition of a random mixture, unequal prevalence, biased means
T1L two lower-bound families
T2  every rational symmetric matrix is realised by perfectly calibrated scores
P   floating-point pilot: typical (not worst-case) sparsity gaps
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from math import log
H=F(1,2)

def pair(pos,neg):
    return sum(a*b*(1 if x>y else H if x==y else 0) for x,a in pos.items() for y,b in neg.items())
def rref(rows):
    a=[r[:] for r in rows]; h=0; piv=[]
    for j in range(len(a[0])):
        i=next((i for i in range(h,len(a)) if a[i][j]!=0),None)
        if i is None: continue
        a[h],a[i]=a[i],a[h]; s=a[h][j]; a[h]=[v/s for v in a[h]]
        for i in range(len(a)):
            if i!=h and a[i][j]!=0:
                c=a[i][j]; a[i]=[u-c*v for u,v in zip(a[i],a[h])]
        piv.append(j); h+=1
        if h==len(a): break
    return a,piv
def nullvec(rows,n):
    a,piv=rref(rows); free=[j for j in range(n) if j not in piv]
    if not free: return None
    d=[F(0)]*n; d[free[0]]=F(1)
    for r,j in zip(a,piv): d[j]=-r[free[0]]
    return d
def vertex(x,rows):
    """Move to a vertex of {v>=0 : rows v = rows x}."""
    x=x[:]
    while True:
        S=[i for i,v in enumerate(x) if v>0]
        d=nullvec([[r[i] for i in S] for r in rows],len(S))
        if d is None: return x
        if min(d)>=0: d=[-v for v in d]
        t=min(x[i]/-v for i,v in zip(S,d) if v<0)
        for i,v in zip(S,d): x[i]+=t*v
def decompose(w,rows):
    out=[]; left=F(1); x=w[:]
    while left>0:
        v=vertex(x,rows); lam=min(x[i]/v[i] for i in range(len(x)) if v[i]>0)
        out.append((left*lam,v)); left*=1-lam
        if lam==1: break
        x=[(a-lam*b)/(1-lam) for a,b in zip(x,v)]
    return out

# A model in a group is {score:(mass with Y=1, mass with Y=0)}
def mix(models,w):
    o={}
    for m,u in zip(models,w):
        for s,(a,b) in m.items():
            p,q=o.get(s,(F(0),F(0))); o[s]=(p+u*a,q+u*b)
    return o
def scaled_auc(m):   # p(1-p)*AUC
    return pair({s:a for s,(a,b) in m.items()},{s:b for s,(a,b) in m.items()})
def prev(m): return sum(a for a,b in m.values())
def mean(m): return sum(s*(a+b) for s,(a,b) in m.items())
def ece(m): return sum(abs(a-s*(a+b)) for s,(a,b) in m.items())
def cuts(mixm,m):
    """Constraints F(t_j) and F(t_j-) at the j/m quantiles of the target mixture."""
    c=F(0); out=[]; js=iter(range(1,m)); j=next(js,None)
    for s in sorted(mixm):
        c+=sum(mixm[s])
        if j is not None and c>=F(j,m): out.append(s)
        while j is not None and c>=F(j,m): j=next(js,None)
    return out
def random_model(rng,p,L,noise):
    """Grid model with prevalence p and miscalibration roughly controlled by noise."""
    pts=[F(i,L) for i in range(L+1)]
    z=[F(rng.choice([0,0,1,2,5,9])) for _ in pts]; z[0]+=1; z[-1]+=1
    M=sum(z); z=[v/M for v in z]; mu=sum(s*v for s,v in zip(pts,z))
    # tilt to mean p by mixing with an endpoint atom
    if mu>p: lam=p/mu; z=[lam*v for v in z]; z[0]+=1-lam
    else: lam=(1-p)/(1-mu); z=[lam*v for v in z]; z[-1]+=1-lam
    pos=[s*v for s,v in zip(pts,z)]; neg=[(1-s)*v for s,v in zip(pts,z)]
    # move label mass between two scores, keeping prevalence but breaking calibration
    for _ in range(3):
        i,j=rng.randrange(L+1),rng.randrange(L+1); t=min(pos[i],neg[j])*noise
        pos[i]-=t; neg[i]+=t; neg[j]-=t; pos[j]+=t
    # biased mean: shift some mass to a different score without touching labels
    i,j=rng.randrange(L+1),rng.randrange(L+1)
    a,b=pos[i]*noise/2,neg[i]*noise/2; pos[i]-=a;neg[i]-=b;pos[j]+=a;neg[j]+=b
    return {s:(a,b) for s,a,b in zip(pts,pos,neg) if a+b>0}

def test_T1(trials=150):
    rng=Random(7); tight=0; supp_ok=True; used=0
    for t in range(trials):
        n=rng.choice([9,14,20]); noise=rng.choice([F(0),F(1,20),F(1,4),F(1)]); L=rng.choice([8,16,24])
        G=[]
        for _ in range(n):
            p=F(rng.randint(2,8),10); perfect={F(0):(F(0),1-p),F(1):(p,F(0))}
            G.append((perfect if t%2 else random_model(rng,p,L,noise),random_model(rng,p,L,noise)))
        r=[rng.randint(1,9) for _ in G]; w=[F(v,sum(r)) for v in r]
        A=[g[0] for g in G]; B=[g[1] for g in G]
        eps=max(max(ece(a),ece(b)) for a,b in G)
        Aw,Bw=mix(A,w),mix(B,w); p=prev(Bw); assert p==prev(Aw)
        for m in (2,3,4):
            rows=[[F(1)]*n,[prev(b) for b in B],[mean(a) for a in A],[mean(b) for b in B]]
            for X,Xw in ((A,Aw),(B,Bw)):
                for c in cuts(Xw,m):
                    rows.append([sum(sum(v) for s,v in g.items() if s<=c) for g in X])
                    rows.append([sum(sum(v) for s,v in g.items() if s<c) for g in X])
            dec=decompose(w,rows); assert sum(l for l,_ in dec)==1
            assert all(sum(l*v[i] for l,v in dec)==w[i] for i in range(n))
            k=max(sum(x>0 for x in v) for _,v in dec); assert k<=4*m
            D=lambda v: 2*(scaled_auc(mix(B,v))-scaled_auc(mix(A,v)))
            loss=D(w)-sum(l*D(v) for l,v in dec)
            bound=F(1,4*m*m)+4*eps/m
            assert loss<=bound,(loss,bound)
            tight=max(tight,float(loss/bound)); used+=1
    print(f'T1  {used} exact decompositions passed; largest loss/bound = {tight:.3f}')

def cal(p,interior):
    d=dict(interior); d[F(1)]=p-sum(x*m for x,m in interior.items()); d[F(0)]=1-sum(d.values())
    assert min(d.values())>=0
    return {x:(x*m,(1-x)*m) for x,m in d.items()}
def test_error_family():
    """n=2k groups at prevalence rho; the gap must equal min(1,eps/(2 rho))/(4k) exactly."""
    for rho in (F(1,2),F(1,10),F(1,100)):
        for eps in (F(1,1000),F(1,50),F(1,2)):
            for k in (1,2,4):
                n=2*k; a=min(F(1),eps/(2*rho)); G=[]
                for i in range(n):
                    u=eps/2*F(i+1,n+1); v=u+eps/(4*(n+1)); m={u:(F(0),1-rho),v:(rho*a,F(0))}
                    if a<1: m[F(1)]=(rho*(1-a),F(0))
                    assert ece(m)<=eps and prev(m)==rho; G.append(m)
                auc=lambda w: scaled_auc(mix(G,w))/(rho*(1-rho))
                for w in ([F(1,n)]*n,[F(1,k)]*k+[F(0)]*k,[F(2*i+1,n*n) for i in range(n)]):
                    assert 1-auc(w)==a/2*(1-sum(x*x for x in w))
    print('T1E error family exact: gap = min(1, eps/(2 rho))/(4k) at prevalence 50%, 10%, 1%')
def test_lower():
    print('T1L calibrated family, 2k groups, k then gap*k^2:',end=' ')
    for k in range(1,7):
        r=2*k; xs=[F(1,4)+F(2*i+1,4*r) for i in range(r)]
        K=[[min(x,y)-x*y for y in xs] for x in xs]; s=[sum(q) for q in K]; L=sum(s); c=F(2,3)*min(s)
        for x,u in zip(xs,s): cal(H,{x:c/u})
        best=None
        for S in combinations(range(r),k):
            a,_=rref([[K[i][j] for j in S]+[s[i]] for i in S]); P=sum(q[-1]*s[i] for q,i in zip(a,S))
            best=c*c/P if best is None else min(best,c*c/P)
        print(k,round(float(2*(best-c*c/L)*k*k),4),end=' | ')
    print()

def test_T2(trials=25):
    rng=Random(3)
    for _ in range(trials):
        K=rng.randint(2,4); D=[[F(0)]*K for _ in range(K)]
        for i in range(K):
            for j in range(i,K): D[i][j]=D[j][i]=F(rng.randint(-5,5),5)
        I=lambda i,j: F(int(i==j))
        X=[[(D[i][j]+I(i,j))/2 for j in range(K)] for i in range(K)]
        Y=[[(D[i][j]-I(i,j))/2 for j in range(K)] for i in range(K)]
        n=4*K; big=max(abs(v) for M in (X,Y) for r in M for v in r); d=F(1,2*n)/big
        def law(row):
            Fv=[(F(j)+H)/n for j in range(n)]
            for i,x in enumerate(row):
                for q,sg in enumerate((1,-1,-1,1)): Fv[4*i+q]+=d*x*sg
            pts=[F(j,n) for j in range(n+1)]; ms=[Fv[0]]+[Fv[j]-Fv[j-1] for j in range(1,n)]+[1-Fv[-1]]
            assert min(ms)>=0
            m={x:(x*v,(1-x)*v) for x,v in zip(pts,ms) if v}; assert prev(m)==H==mean(m) and ece(m)==0
            return m
        A=[law(r) for r in X]; B=[law(r) for r in Y]; kap=2*d*d*F(4,n)
        for _ in range(4):
            r=[rng.randint(0,5) for _ in range(K)]; r[0]+=1; w=[F(v,sum(r)) for v in r]
            gap=4*(scaled_auc(mix(B,w))-scaled_auc(mix(A,w)))
            assert gap==kap*sum(w[i]*D[i][j]*w[j] for i in range(K) for j in range(K))
    print(f'T2  {trials} random symmetric matrices realised exactly by perfectly calibrated models')

def pilot():
    """Typical gap between the best k-group mixture and the best mixture, K=9."""
    rng=Random(11); K=9
    def solve(M,S):
        n=len(S); a=[[M[i][j] for j in S]+[-1.0,0.0] for i in S]+[[1.0]*n+[0.0,1.0]]
        for c in range(n+1):
            i=max(range(c,n+1),key=lambda i:abs(a[i][c]))
            if abs(a[i][c])<1e-13: return None
            a[c],a[i]=a[i],a[c]
            for i in range(n+1):
                if i!=c:
                    f=a[i][c]/a[c][c]
                    if f: a[i]=[u-f*v for u,v in zip(a[i],a[c])]
        x=[a[i][-1]/a[i][i] for i in range(n+1)]
        return x[-1] if min(x[:-1])>=0 else None
    for noise in (F(0),F(1)):
        tot=[0.0]*K; hid=[0]*K; N=150
        for _ in range(N):
            A=[random_model(rng,H,12,noise) for _ in range(K)]; B=[random_model(rng,H,12,noise) for _ in range(K)]
            cond=lambda m:({s:float(2*a) for s,(a,b) in m.items()},{s:float(2*b) for s,(a,b) in m.items()})
            A=[cond(m) for m in A]; B=[cond(m) for m in B]
            M=[[pair(B[i][0],B[j][1])-pair(A[i][0],A[j][1]) for j in range(K)] for i in range(K)]
            M=[[float(M[i][j]+M[j][i])/2 for j in range(K)] for i in range(K)]
            best=-9.0; res=[]
            for k in range(1,K+1):
                for S in combinations(range(K),k):
                    v=solve(M,S); best=v if v is not None and v>best else best
                res.append(best)
            for k in range(K):
                g=res[-1]-res[k]; tot[k]+=g/N; hid[k]+=g>1e-9
        print('P   noise',noise,'mean gap by k:',[f'{v:.1e}' for v in tot[:5]],'share with any gap:',[round(h/N,2) for h in hid[:5]])
if __name__=='__main__':
    import sys
    parts=dict(T1=test_T1,lower=test_lower,error=test_error_family,T2=test_T2,pilot=pilot)
    for name in (sys.argv[1:] or parts): parts[name]()
