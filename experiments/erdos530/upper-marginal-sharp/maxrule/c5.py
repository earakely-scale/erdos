# Continuum (q->0) blow-up model: H graph, each vertex i a clique of size ~1/q; U_i = e^{-X_i} ~ U(0,1)
# (first point of clique i). Rule picks independent S(U). J = sum_i int_0^1 u g_i(u)^2 du, g_i(u)=P(i in S|U_i=u).
# Ratio J/alpha(H); clique value 1/2.
import numpy as np, itertools, sys
rng=np.random.default_rng(1)
def indep_sets(n,edges):
    E=set(map(frozenset,edges)); res=[]
    for r in range(1,n+1):
        for S in itertools.combinations(range(n),r):
            if all(frozenset((a,b)) not in E for a,b in itertools.combinations(S,2)): res.append(S)
    return res
def J_of(n,edges,phi,N=2_000_000,B=400):
    U=rng.random((N,n)); P=phi(U)
    sets=indep_sets(n,edges)
    # maximal sets only
    sets=[S for S in sets if not any(set(S)<set(T) for T in sets)]
    M=np.zeros((len(sets),n));
    for k,S in enumerate(sets): M[k,list(S)]=1
    score=P@M.T; choice=score.argmax(1); inS=M[choice]  # N x n
    J=0
    for i in range(n):
        b=np.minimum((U[:,i]*B).astype(int),B-1)
        cnt=np.bincount(b,minlength=B); hit=np.bincount(b,weights=inS[:,i],minlength=B)
        g=hit/np.maximum(cnt,1); uc=(np.arange(B)+0.5)/B
        J+=np.sum(uc*g*g)/B
    return J
c5=[(i,(i+1)%5) for i in range(5)]
for name,phi in [('lin',lambda U:U),('sq',lambda U:U**2),('cube',lambda U:U**3),('sqrt',lambda U:U**0.5),('exp5',lambda U:np.exp(5*U)),('log',lambda U:-np.log1p(-U+1e-12))]:
    J=J_of(5,c5,phi); print(name, 'J=%.4f ratio=%.4f'%(J,J/2)); sys.stdout.flush()
