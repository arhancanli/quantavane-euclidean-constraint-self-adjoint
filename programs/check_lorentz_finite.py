# Theorem 18 of the paper, third program: finite j, floating point, no limit in the volumes. Spins (j,j,1/2,1/2); the part of the sum over
# the triples, with their orientation, and over the permutations of  eps tr(Y_i X_k Y_l)  that is quadratic in one loop variable. J_1 + J_2 = l <= LM.
# LM = 5 is no restriction, because the other spins add up to at most 5; with LM = 3 or 4 the values are wrong. The rotation of the
# loop variable is added to J_1 as a whole, which makes no difference in the limit. Printed are the squared norms for the two gauge invariant states.
# They must approach the values 0 and 7.2409 of the limit formula (check_lorentz_limit.py) with an error of order 1/j.
# Control: with X_3 + X_4 in place of X_3 - X_4, that is, with the wrong orientation of the triple (1,2,4), they do not. About three minutes.
import numpy as np, scipy.sparse as sp, sys
r=np.sqrt(.5)
s2=[sp.csr_matrix(x) for x in (np.array([[0,.5],[.5,0]]),np.array([[0,-.5j],[.5j,0]]),np.diag([.5,-.5]))]
s3=[sp.csr_matrix(x) for x in (np.array([[0,r,0],[r,0,r],[0,r,0]]),np.array([[0,-1j*r,0],[1j*r,0,-1j*r],[0,1j*r,0]]),np.diag([1.,0,-1]))]
eb=[np.array([-r,0,r],complex),np.array([1j*r,0,1j*r],complex),np.array([0,1,0],complex)]
def own(j,LM):
    st=[(l,m) for l in range(LM+1) for m in range(l,-l-1,-1)]; ix={q:i for i,q in enumerate(st)}; n=len(st)
    Lz=np.diag([float(m) for l,m in st]); Lp=np.zeros((n,n)); Az=np.zeros((n,n)); Ap=np.zeros((n,n)); be=lambda l:np.sqrt(((2*j+1)**2-l*l)/(4*(4*l*l-1.)))
    for (l,m),i in ix.items():
        if m<l: Lp[ix[l,m+1],i]=np.sqrt(l*(l+1)-m*(m+1.))
        if l>0 and abs(m)<l: Az[ix[l-1,m],i]=Az[i,ix[l-1,m]]=be(l)*np.sqrt(l*l-m*m)
        if l>0 and m+1<=l-1: Ap[ix[l-1,m+1],i]=be(l)*np.sqrt((l-m)*(l-m-1.))
        if l<LM: Ap[ix[l+1,m+1],i]=-be(l+1)*np.sqrt((l+m+1.)*(l+m+2.))
    c=lambda z,p:[sp.csr_matrix(x) for x in ((p+p.T)/2,(p-p.T)/2j,z)]
    L=c(Lz,Lp); A=c(Az,Ap); J1=[x*.5+y for x,y in zip(L,A)]; return J1,[x-y for x,y in zip(L,J1)],n
def kr(o):
    x=sp.csr_matrix(np.eye(1))
    for y in o: x=sp.kron(x,y,format='csr')
    return x
class Sys:
    def __init__(S,j,LM,right):
        S.right=right
        J1,J2,n=own(j,LM); S.j=j; S.d=(n,2,2,2,2,3,3); Id=[sp.identity(x,format='csr') for x in S.d]
        em=lambda p,x:kr([x if q==p else Id[q] for q in range(7)])
        S.G=[[em(0,x) for x in J1],[em(0,x) for x in J2],[em(1,x) for x in s2],[em(2,x) for x in s2]]; S.T=[em(3,x) for x in s2]; S.T1=[em(4,x) for x in s2]; S.l=[[em(p,x) for x in s3] for p in (5,6)]
        S.m=np.round(2*(sum(g[2] for g in S.G)+S.T[2]+S.T1[2]+S.l[0][2]+S.l[1][2]).diagonal().real).astype(int); S.Q={}; S.mem={}
    def V(S,v,k,n,s):      # |Q|^(1/2)/j^(1/2) with J_k -> +T (k=0: none), J_n -> +T1 (n=0: none), s loop slots added to J_1
        key=(k,n,s)
        if key not in S.Q:
            G=[list(x) for x in S.G]; ad=lambda q,X:G.__setitem__(q,[a+b for a,b in zip(G[q],X)])
            if k: ad(k-1,S.T)
            if n: ad(n-1,S.T1)
            for q in range(s): ad(0,S.l[q])
            a,b,e,f=G; x=lambda A,B:[A[1]@B[2]-A[2]@B[1],A[2]@B[0]-A[0]@B[2],A[0]@B[1]-A[1]@B[0]]; c=x(a,b); g=x(e,f)
            Q=sum(c[i]@(e[i]-f[i])+(a[i]+b[i])@g[i] for i in range(3)); S.Q[key]=((Q+Q.conj().T)/2/S.j).tocsr()
        o=np.zeros_like(v); Q=S.Q[key]
        for M in np.unique(S.m[np.abs(v)>1e-13]):
            i=np.where(S.m==M)[0]
            if (key,M) not in S.mem: S.mem[key,M]=np.linalg.eigh(Q[i][:,i].toarray())
            w,u=S.mem[key,M]; o[i]=u@(np.sqrt(abs(w))*(u.conj().T@v[i]))
        return o
    # vectors w: array (n,2,2,2,3,3) = own,s3,s4,T,loop1,loop2; unused loop slots sit in the middle component (m=0)
    def up(S,w,B): z=np.zeros(S.d,complex); z[:,:,:,:,B]=w; return z.reshape(-1)
    def v(S,w,k,s): return S.V(S.up(w,0),k,0,s).reshape(S.d)[:,:,:,:,0]
    def X(S,z,k,s): return S.V(z,k,4,s)-S.V(z,k,3,s) if S.right else 2*S.V(z,k,0,s)-S.V(z,k,3,s)-S.V(z,k,4,s)
    def se(S,z,s):         # sum_b sigma_b(T1) x e_b in loop slot s (which holds m=0 before)
        z=z.reshape(S.d); z=z[...,1,:] if s==0 else z[...,1]; o=0
        for b in range(3): y=np.einsum('eg,abcdgx->abcdex',2*s2[b].toarray(),z); o=o+(np.einsum('abcdex,f->abcdefx',y,eb[b]) if s==0 else np.einsum('abcdex,f->abcdexf',y,eb[b]))
        return o.reshape(-1)
    def H(S,w,k,s):
        o=0
        for B in (0,1):
            z=S.up(w,B); o=o+(S.se(S.X(z,k,s),s)+S.X(S.se(z,s),k,s+1)).reshape(S.d)[:,:,:,:,B]
        return o
    def K(S,w,k,s): return S.v(S.H(w,k,s),k,s+1)-S.H(S.v(w,k,s),k,s)
def run(j,LM,right=True):
    S=Sys(j,LM,right); n=S.d[0]; q=1/np.sqrt(3); f0=np.zeros((n,2,2),complex); f0[0,0,1],f0[0,1,0]=r,-r
    f1=np.zeros((n,2,2),complex); f1[1,1,1]=q; f1[2,0,1]=f1[2,1,0]=-q*r; f1[3,0,0]=q; out=[]
    for f in (f0,f1):
        res=np.zeros((n,2,2,3,3),complex)
        for A in (0,1):
            w=np.zeros((n,2,2,2,3,3),complex); w[:,:,:,A,1,1]=f; k0=S.K(w,0,0); Y={k:k0-S.K(w,k,0) for k in (1,2,3,4)}
            for i in (1,2,3,4):
                acc=0
                for tr,sg in (((1,2,3),1),((1,2,4),-1),((1,3,4),1),((2,3,4),1)):
                    if i not in tr: continue
                    p=tr.index(i)
                    for a,b,e in ((1,2,1),(2,1,-1)):
                        jj,k=tr[(p+a)%3],tr[(p+b)%3]; acc=acc+sg*e*(S.v(Y[k],0,1)-S.v(Y[k],jj,1))
                z=S.K(acc,0,1)-S.K(acc,i,1); res+=z[:,:,:,A]
        res=res+np.swapaxes(res,3,4); out.append(np.linalg.norm(res)**2)
    return out
failed=0
def check(ok,text):
    global failed
    failed+=not ok; print("ok     " if ok else "FAILED ",text,flush=True)
limit=(0.,7.2409); d=[]
for j in (300.,3000.):
    v=sorted(run(j,5)); d.append(max(abs(a-b) for a,b in zip(v,limit))); print("j = %g: squared norms %.4f and %.4f"%(j,*v),flush=True)
check(d[1]<.02 and 5<d[0]/d[1]<20,"distance to the limit values %.4f and %.4f, of order 1/j"%tuple(d))
v=sorted(run(300.,5,False)); check(max(abs(a-b) for a,b in zip(v,limit))>.5,"control, wrong orientation of one triple: %.4f and %.4f"%tuple(v))
print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
sys.exit(failed>0)
