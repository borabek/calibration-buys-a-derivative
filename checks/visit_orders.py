"""Least eigenvalue of the averaged quadratic form in the theorem on visits, on vectors with sum zero, for independent random orders of n groups at J visits."""
import numpy as np
rng=np.random.default_rng(0)
for n in (16,32,64,128):
    for J in (4,16,64):
        if J>n: continue
        M=np.zeros((n,n)); T=np.array([[n-1-max(a,b) for b in range(n)] for a in range(n)],float)
        for _ in range(J): q=rng.permutation(n); M+=T[np.ix_(q,q)]/J
        C=np.eye(n)-1/n; e=np.linalg.eigvalsh(C@M@C)[1]/(4*n); assert e*n/J >= 1/(128*np.pi**2*np.log(2*n)); print(n,J,'least/(J/n)',round(e*n/J,4),'proved',round(1/(128*np.pi**2*np.log(2*n)),5))
