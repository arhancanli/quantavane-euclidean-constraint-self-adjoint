# Theorem 18 of the paper, second program: the matrices t^{ab} of Section 8 for real a, b, in floating point, written independently of
# check_lorentz.py. Limit j -> infinity, spins (j,j,s,s), signs 123:+ 124:- 134:+ 234:+.
# For s = 1 the norm of t^{xx} on the states with m_3 + m_4 = 0 must be twice the number enclosed by check_lorentz.py. For s = 1/2 the squared norms
# of the part that is quadratic in the loop variable, 0 and 7.2409, are compared with finite j in check_lorentz_finite.py.
# Control: with two equal labels, (1,1,4) in place of (1,3,4), the antisymmetric sum vanishes.
import numpy as np, sys
def spin(j):
    d=int(round(2*j))+1; m=j-np.arange(d); p=np.diag(np.sqrt(j*(j+1)-m[1:]*(m[1:]+1)),1)
    return [(p+p.T)/2,(p-p.T)/2j,np.diag(m).astype(complex)]
def run(s3,s4):
    js=[s3,s4,.5,.5,.5,.5]; S=[spin(j) for j in js]; ds=[x[0].shape[0] for x in S]
    def emb(k,M,n):
        r=np.eye(1)
        for i in range(n): r=np.kron(r,M if i==k else np.eye(ds[i]))
        return r
    def ops(n): return [[emb(k,S[k][a],n) for a in range(3)] for k in range(n)]
    add=lambda *L:[sum(X[a] for X in L) for a in range(3)]
    cz=lambda A,B:A[0]@B[1]-A[1]@B[0]
    def V(A,B,C,m):                       # |2 AxB + AxC - BxC|_z^(1/2), block by block in the conserved m
        q=2*cz(A,B)+cz(A,C)-cz(B,C); out=np.zeros_like(q)
        for v in np.unique(np.round(m,3)):
            i=np.where(abs(m-v)<1e-6)[0]; b=q[np.ix_(i,i)]; assert np.abs(b-b.conj().T).max()<1e-10
            w,u=np.linalg.eigh(b); out[np.ix_(i,i)]=(u*np.sqrt(abs(w)))@u.conj().T
        return out
    O4=ops(4); O6=ops(6); z4=np.real(np.diag(add(*O4)[2])); z6=np.real(np.diag(add(*O6)[2]))
    J3,J4,T,Tp=O4; V0=[None]*5
    V0[0]=V(J3,J4,add(T,Tp),z4); V0[1]=V(J3,J4,Tp,z4); V0[3]=V(add(J3,T),J4,Tp,z4); V0[4]=V(J3,add(J4,T),Tp,z4)
    cup=np.array([0,1,-1,0])/np.sqrt(2); C1=np.kron(np.eye(len(z4)),cup[:,None]); C0=np.kron(np.eye(ds[0]*ds[1]),cup[:,None])
    J3,J4,T,Tp,T1,T1p=O6; SG=[2*T1[a] for a in range(3)]
    def h(k):
        A=add(J3,T) if k==3 else J3; B=add(J4,T) if k==4 else J4; R=add(T,Tp) if k==0 else Tp
        full=V(A,B,add(R,T1,T1p),z6); r=[0,0,0]
        for n,sg in ((3,1),(4,-1)):
            X=full-V(add(A,T1) if n==3 else A, add(B,T1) if n==4 else B, add(R,T1p),z6)
            for a in range(3): r[a]=r[a]+sg*2*C1.T@(SG[a]@X+X@SG[a])@C1
        return r
    H={k:h(k) for k in (0,1,3,4)}; K={k:[V0[k]@M-M@V0[k] for M in H[k]] for k in H}
    Y={k:[K[0][a]-K[k][a] for a in range(3)] for k in (1,3,4)}; X={k:V0[0]-V0[k] for k in (1,3,4)}
    def tab(lab,a,b):
        r=0
        for i,j,k,sg in ((0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(2,1,0,-1),(1,0,2,-1)): r=r+sg*C0.T@Y[lab[i]][a]@X[lab[j]]@Y[lab[k]][b]@C0
        return r
    m=np.real(np.diag(S_pair(S[0],S[1]))); i=np.where(abs(m)<1e-6)[0]; res={}; Gm=0
    for a in range(3):
        for b in range(a,3):
            t=2*(tab((1,3,4),a,b)+tab((1,3,4),b,a)); res['xyz'[a]+'xyz'[b]]=np.linalg.norm(t[:,i],2); Gm=Gm+(1 if a==b else 2)*4*t[:,i].conj().T@t[:,i]
    ctl=max(np.abs(tab((1,1,4),a,a)).max() for a in range(3))
    return res,ctl,np.linalg.eigvalsh(Gm)
def S_pair(a,b): return np.kron(a[2],np.eye(b[2].shape[0]))+np.kron(np.eye(a[2].shape[0]),b[2])
failed=0
def check(ok,text):
    global failed
    failed+=not ok; print("ok     " if ok else "FAILED ",text)
r1,c1,g1=run(1.,1.); r2,c2,g2=run(.5,.5)
check(abs(r1['xx']-2*3.047286)<1e-4,"s = 1: norm of t^{xx} = %.5f = 2 x %.5f"%(r1['xx'],r1['xx']/2))
check(abs(g2[0])<1e-6 and abs(g2[1]-7.2409)<1e-3,"s = 1/2: squared norms %.4f and %.4f"%(abs(g2[0]),g2[1]))
check(max(c1,c2)<1e-10,"control: with two equal labels the sum vanishes, %.0e"%max(c1,c2))
print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
sys.exit(failed>0)
