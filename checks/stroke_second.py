"""Second method for the two new studies: the published risk and age on the stroke file, blends drawn at random and by hill climbing with direct weighted pair counts, against the stored bounds"""
import json, sys; sys.path.insert(0,'study')
import numpy as np, pandas as pd, stroke_hospitals as h
d,_=h.table('data/stroke/ist.csv'); o=json.load(open('results/stroke_hospitals.json')); rng=np.random.default_rng(1); worst=1
for tag,(codes,name) in h.OUT.items():
    y=d.OCCODE.isin(codes).to_numpy().astype(int); S,half=h.fit(d,y,name)
    for what,g in (('hospitals',d.HOSPNUM.to_numpy()),('countries',d.CNTRYNUM.to_numpy())):
        ok=[q for q in np.unique(g) if all(min(y[(g==q)&(half==t)].sum(),(1-y[(g==q)&(half==t)]).sum())>=10 for t in (1,2))]; k=np.isin(g,ok); gg=np.searchsorted(ok,g[k]); yy=y[k]; n=np.bincount(gg)
        def auc(s,w):
            W=w[gg]/n[gg]; i=np.argsort(s,kind='stable'); s=s[i]; a=W[i]*yy[i]; b=W[i]*(1-yy[i]); u=np.unique(s,return_inverse=True)[1]; P=np.bincount(u,a); N=np.bincount(u,b); return (P*(np.cumsum(N)-N/2)).sum()/(P.sum()*N.sum())
        for r in rng.choice(o['parts'][f'{tag}, {what}']['comparisons'],6,replace=False):
            A,B=S[f"{r['A']}|{r['version']}"][k],S[f"{r['B']}|{r['version']}"][k]; f=lambda w:auc(B,w)-auc(A,w)
            K=len(ok); one=[f(np.eye(K)[i]) for i in range(K)]; top=np.argsort(one)[::-1]; best=max(one); w=np.eye(K)[top[0]]
            for _ in range(150):
                v=w*rng.uniform(.3,1); v[rng.integers(K)]+=rng.random()*.5; v/=v.sum(); x=f(v)
                if x>best: best,w=x,v
            assert abs(max(one)-r['single'])<1e-9 and best<=r['upper']+1e-9,(r,best); worst=min(worst,r['upper']-best)
        print(tag,what,len(ok),'groups: single wins agree, no blend above the stored bound',flush=True)
print('smallest distance to a bound',worst)
