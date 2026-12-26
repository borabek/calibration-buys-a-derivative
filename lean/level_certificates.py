"""Writes the certificates for evenly spaced levels: BlendAudit/LevelData.lean, LevelFive1-2.lean and LevelTwelve1-3.lean.

    python lean/level_certificates.py FOLDER        (about half a minute; needs numpy and scipy)

The shifts are cut into cells. For a cell and a set of groups a linear program proposes a function of the place and one multiplier for each level.
The set is made as large as possible, and sets are added until every choice of k groups lies in one of them. The numbers are rounded to integers.
Nothing here has to be trusted: Lean checks every certificate in its kernel (BlendAudit/LevelCheck.lean)."""
import itertools, multiprocessing as mp, os, sys, time
from fractions import Fraction as Q
from math import ceil, gcd, lcm
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'checks')); from fixed_levels import small, large

def ends(f,a,b):
    out=[]
    for t in (a,b):
        rows=[]
        for j in range(f.k):
            l,mid=(t+j)/f.k,((a+b)/2+j)/f.k; q=next(p for p in range(f.P) if f.Fw[p]>=mid); L=f.Fw[q-1] if q else Q(0); r=(l-L)/(f.Fw[q]-L); assert 0<=r<=1
            rows.append([(1-r)*(g[q-1] if q else 0)+r*g[q]-l for g in f.F])
        out.append(rows)
    return out                                   # out[end][j][g] = phi_g(l_j) - l_j
def value(f,A,E,goal,start=None,cuts=40):
    """max over (e, lam) of min over g in A, both ends; returns bound, place function e (centred), lam (sum zero)"""
    n=len(A); k=f.k; Hf=f.Gf[np.ix_(A,A)]; H=np.block([[Hf,Hf],[Hf,Hf]]); C=np.array([[float(E[e][j][g])-float(E[e][0][g]) for e in (0,1) for g in A] for j in range(1,k)])
    x=np.full(2*n,.5/n) if start is None else start; pts=[x]; lo=-1e9; best=None; big=1e4; m=k-1
    for _ in range(cuts):
        T=np.array([2*H@p for p in pts]); r=np.array([p@H@p for p in pts]); o=len(pts); z=np.zeros
        M=np.block([[T,-np.ones((o,1)),z((o,2*m))]]); EQ=np.vstack([np.r_[np.ones(2*n),0,z(2*m)],np.c_[C,z((m,1)),np.eye(m),-np.eye(m)]])
        s=linprog(np.r_[z(2*n),1,np.full(2*m,big)],A_ub=M,b_ub=r,A_eq=EQ,b_eq=np.r_[1,z(m)],bounds=[(0,None)]*(2*n)+[(None,None)]+[(0,None)]*(2*m),method='highs')
        if s.status: return lo,best
        al=-s.ineqlin.marginals; mu=s.eqlin.marginals[1:]; p=sum(a*q for a,q in zip(al,pts)); co=2*H@p-p@H@p-mu@C; v=co.min()
        if v>lo: lo=v; pg=np.zeros(f.N); 
        if v>=lo: np.add.at(pg,list(A)+list(A),p); best=(pg,np.r_[mu.sum(),-mu])
        if lo>=goal: return lo,best
        y=s.x[:2*n]; feas=s.x[2*n+1:].sum()<1e-9
        if feas and goal<1e8 and y@H@y<goal: return lo,best
        if goal>1e8 and feas and y@H@y<lo+1e-4: return lo,best
        pts.append(y)
    return lo,best

class Whole:
    def __init__(s,f,mass,wt,wd,R):
        s.f=f; s.mass,s.wt,s.wd,s.R,s.k=mass,wt,wd,R,f.k; s.Om,s.La=sum(wt),sum(wd); s.N,s.P=len(mass),len(wd); r=range
        s.low=[[sum(m[:i]) for i in r(s.P)] for m in mass]; s.om=[sum(w*m[i] for w,m in zip(wt,mass)) for i in r(s.P)]; s.Cl=[sum(s.om[:i]) for i in r(s.P)]
        s.U=[[s.wd[i]*(s.Om*(s.low[g][i]+mass[g][i])-s.Cl[i]-s.om[i]) for i in r(s.P)] for g in r(s.N)]; s.l=lcm(*s.om)
def fams():
    five=[[2,0,0,0,0,0],[0,0,2,0,0,0],[0,0,0,2,0,0],[0,0,0,0,0,2],[0,1,0,0,1,0]]; u=[r+[0] for r in five]+[[0]*6+[2]]
    return {'small':Whole(small,five,[4,5,5,4,5],[4,1,5,1,4,1],60000),'large':Whole(large,[r+[0]*7 for r in u]+[[0]*7+r for r in u],[14,13,13,14,15,15]*2,[2,3,3,3,2,3,4]*2,84000)}
def fix(E,wd):                      # integers next to E with sum wd*E = 0
    X=[round(x) for x in E]; r=sum(a*b for a,b in zip(wd,X))
    while r:
        i=min((i for i in range(len(X)) if abs(r-wd[i]*(1 if r>0 else -1))<abs(r)),key=lambda i:abs(X[i]-(1 if r>0 else -1)-E[i]),default=None)
        if i is None:           # use two entries whose lengths differ by one
            a=next(i for i in range(len(X)) if wd[i]==3); b=next(i for i in range(len(X)) if wd[i]==2); X[a]-=1; X[b]+=1; r-=1; continue
        s=1 if r>0 else -1; X[i]-=s; r-=s*wd[i]
    assert sum(a*b for a,b in zip(wd,X))==0; return X
def table(F,T,Z):
    k=F.k; q=[]
    for j in range(k):
        c=[i for i in range(F.P) if k*Z*F.Cl[i]<=2*F.Om*(j*Z+T) and 2*F.Om*(j*Z+T+1)<=k*Z*(F.Cl[i]+F.om[i])]
        if not c: return None
        q.append(c[0])
    D=2*k*Z*F.l; Y=[]
    for t in (T,T+1):
        Y.append([[D//(2*F.om[q[j]]*k*Z)*(k*Z*F.low[g][q[j]]*F.om[q[j]]+(2*F.Om*(j*Z+t)-k*Z*F.Cl[q[j]])*F.mass[g][q[j]]-2*F.om[q[j]]*(j*Z+t)) for j in range(k)] for g in range(F.N)])
    g=gcd(D,*[x for y in Y for r in y for x in r]); return q,D//g,[[[x//g for x in r] for r in y] for y in Y]
def cert(F,tab,A,b,h,goal):
    q,D,Y=tab; pg,mu=b; X=np.array([[float(x) for x in r] for r in F.f.F])-np.array([float(x) for x in F.f.Fw]); l=np.array(F.wd)/F.La; e=pg@X; e-=l@e; sc=12*F.k**2   # e in units of F; the cost had the factor 12 k^2
    E=fix(e*F.R,F.wd); L=[round(m/sc*F.La*F.R**2) for m in mu]; L[0]-=sum(L); dot=lambda a,c: sum(x*y for x,y in zip(a,c))
    B=F.Om*D*(sum(w*x*x for w,x in zip(F.wd,E))+h); ok=[all(B<=D*F.R*dot(F.U[g],E)+F.Om*dot(Y[t][g],L) for t in (0,1)) for g in range(F.N)]
    if not all(ok[g] for g in A): return None
    return sum(1<<g for g in range(F.N) if not ok[g]),E,L,B
def work(a):
    name,T,Z,goal=a; F=FAM[name]; tab=table(F,T,Z); sc=12*F.k**2; h=ceil(Q(goal)*F.La*F.R**2/sc)
    if tab is None: return a,None
    f=F.f; Es=ends(f,Q(T,Z),Q(T+1,Z)); left={sum(1<<i for i in c) for c in itertools.combinations(range(F.N),F.k)}; out=[]; rng=np.random.default_rng(T*1000+Z)
    while left:
        m=sorted(left)[rng.integers(len(left))]; I=[g for g in range(F.N) if m>>g&1]; v,b=value(f,I,Es,float(goal)*HI)
        if v<float(goal)*LO: return a,None
        A=I; rest=[g for g in range(F.N) if g not in I]; rng.shuffle(rest)
        for g in rest:
            c=sorted(A+[g]); v2,b2=value(f,c,Es,float(goal)*HI)
            if v2>=float(goal)*LO: A,b=c,b2
        c=cert(F,tab,A,b,h,goal)
        if c is None: return a,'round'
        left={s for s in left if s&c[0]}; out.append(c)
    # drop certificates that are not needed
    al=[sum(1<<i for i in c) for c in itertools.combinations(range(F.N),F.k)]
    for c in sorted(out,key=lambda c:-bin(c[0]).count('1')):
        o=[d for d in out if d is not c]
        if all(any(not s&d[0] for d in o) for s in al): out=o
    return a,(T,Z,tab,h,out)
FAM=fams(); HI,LO=1.004,1.003


def grid(n=368):
    """Cells of equal length for the five groups, each with its own best bound."""
    with mp.Pool(4) as p: r=p.map(best,[(i,n) for i in range(n)],chunksize=4)
    assert all(isinstance(c,tuple) for c in r); return r
def best(a):
    global HI,LO; HI,LO=1.0008,1.0005; T,Z=a; F=FAM['small']; Es=ends(F.f,Q(T,Z),Q(T+1,Z)); b=min(value(F.f,list(I),Es,1e9)[0] for I in itertools.combinations(range(5),3))
    return work(('small',T,Z,Q(int(b*.9988*10**5),10**5)))[1]
def halving(goal=Q(51,50)):
    """Cells for the twelve groups, halved until the bound is reached."""
    todo=[('large',i,48,goal) for i in range(48)]; done=[]
    with mp.Pool(8) as p:
        while todo:
            r=p.map(work,todo,chunksize=1); todo=[]
            for a,c in r:
                if isinstance(c,tuple): done.append(c); continue
                if a[2]>400: sys.exit('no certificate found')
                todo+=[(a[0],2*a[1],2*a[2],goal),(a[0],2*a[1]+1,2*a[2],goal)]
    return sorted(done,key=lambda c:Q(c[0],c[1]))

def L(x): return '['+', '.join(map(str,x))+']'
def LL(x): return '['+',\n    '.join(L(r) for r in x)+']'
def fam(F,name): return f"def {name} : Family where\n  k := {F.k}\n  Om := {F.Om}\n  La := {F.La}\n  R := {F.R}\n  mass := {LL(F.mass)}\n  wt := {L(F.wt)}\n  wd := {L(F.wd)}\n  om := {L(F.om)}\n  cl := {L(F.Cl)}\n  low := {LL(F.low)}\n  U := {LL(F.U)}\n"
def sets(F): return L(sorted(sum(1<<i for i in c) for c in itertools.combinations(range(F.N),F.k)))
def one(c):
    T,Z,(q,d,Y),h,cs=c; J=lambda y:'['+', '.join(map(L,y))+']'
    return f"  ⟨{T}, {Z}, {d}, {h}, {L(q)},\n   {J(Y[0])},\n   {J(Y[1])},\n   ["+',\n    '.join(f"⟨{b}, {L(E)}, {L(l)}, {B}⟩" for b,E,l,B in cs)+"]⟩"
def cells(D,file,name,F,ss,cs,what):
    n=8; parts=[cs[i:i+n] for i in range(0,len(cs),n)]; t=f"import BlendAudit.LevelData\n\n/-!\n# Certificates: {what}\n\nEach entry is a cell of shifts with its certificates, see `LevelCheck.lean`.\n-/\n\nnamespace BlendAudit.Levels\n\nset_option maxRecDepth 100000\n\n"
    for i,p in enumerate(parts): t+=f"def {name}{i} : List Cell := [\n"+',\n'.join(map(one,p))+f"]\ntheorem {name}{i}_ok : {name}{i}.all (Cell.ok {F} {ss}) = true := by decide +kernel\n\n"
    t+=f"def {name} : List Cell := "+' ++ '.join(f'{name}{i}' for i in range(len(parts)))+f"\ntheorem {name}_ok : {name}.all (Cell.ok {F} {ss}) = true := by\n  simp only [{name}, List.all_append, "+', '.join(f'{name}{i}_ok' for i in range(len(parts)))+", Bool.and_self]\n\nend BlendAudit.Levels\n"
    open(os.path.join(D,file+'.lean'),'w').write(t)

if __name__=='__main__':
    D=sys.argv[1]; t0=time.time(); small5,big=FAM['small'],FAM['large']; m,g=grid(),halving()
    good="""theorem {n}_good : {n}.Good {N} {P} := by
  constructor <;> decide +kernel
"""
    open(os.path.join(D,'LevelData.lean'),'w').write(f"""import BlendAudit.LevelChain

/-!
# Two families for the evenly spaced levels

`fiveGroups` has five groups on six places, for three levels. `twelveGroups` has twelve groups on fourteen places, for seven levels: a unit of six groups on seven places, twice. Each group has all its
mass at one place, or one half at each of two places.
-/

namespace BlendAudit.Levels

{fam(small5,'fiveGroups')}
{fam(big,'twelveGroups')}
{good.format(n='fiveGroups',N=5,P=6)}
{good.format(n='twelveGroups',N=12,P=14)}
/-- All choices of three groups, and all choices of seven groups. -/
def threes : List ℕ := {sets(small5)}
def sevens : List ℕ := {sets(big)}

theorem threes_eq : threes = masks 5 3 := by decide +kernel
theorem sevens_eq : sevens = masks 12 7 := by decide +kernel

end BlendAudit.Levels
""")
    for i in range(2): cells(D,f'LevelFive{i+1}',f'five{"AB"[i]}','fiveGroups','threes',m[184*i:184*i+184],f'five groups and three levels, part {i+1} of 2')
    for i in range(3): cells(D,f'LevelTwelve{i+1}',f'twelve{"ABC"[i]}','twelveGroups','sevens',g[30*i:30*i+30],f'twelve groups and seven levels, part {i+1} of 3')
    print('%d cells and %d certificates, %.0f s'%(len(m)+len(g),sum(len(c[4]) for c in m+g),time.time()-t0))
