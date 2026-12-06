"""Per-point (F4) Lagrangian certificates with an optional split on N = #{other blocks j : a_j >= 1}.
Classes of the points of block B0: low (A points, eps=0), class 1 (m1 points, eps=1), class 2 (m2 points,
eps>=2, total excess T2).  Block types tau=(a,c1,c2), n=a+c1+c2.  Summed per-point inequalities:
  sum a + A = r0 A;  sum c1 + m1 = (r0+1) m1;  sum c2 + m2 = r0 m2 + T2
  sum a n + A v <= A k r0;  sum c1 n + m1 v <= m1 k (r0+1);  sum c2 n + m2 v <= k (r0 m2 + T2)
Cert4 = [A, m2, Nlo, Nhi, mua, mu1, mu2, la, l1, l2, nu, beta] with
  g = mua a n + mu1 c1 n + mu2 c2 n - la a - l1 c1 - l2 c2 + nu [a>=1] >= beta on the box, and
  (b-1) beta > mua(A k r0 - A v) + mu1(m1 k (r0+1) - m1 v) + mu2(k(r0 m2+T2) - m2 v)
               - la (r0-1) A - l1 r0 m1 - l2 ((r0-1) m2 + T2) + nu N   for every N in [Nlo,Nhi].
Output certs4.json : {case: {"al": [...], "certs4": [...]}}"""
import json, sys, numpy as np
from scipy.optimize import linprog
def params(v,k,b):
    r0=-(-(v-1)//(k-1)); return r0, b*k-v*r0
def profiles(k,A,e):
    h=k-A; out=[]
    for m2 in range(h+1):
        m1=h-m2; T2=e-m1
        if T2<0 or T2<2*m2 or (m2==0 and T2!=0): continue
        out.append((m1,m2,T2))
    return out
def coefs(v,k,b,A,m1,m2,T2):
    r0,E=params(v,k,b)
    X=[A*k*r0-A*v, m1*k*(r0+1)-m1*v, k*(r0*m2+T2)-m2*v, (r0-1)*A, r0*m1, (r0-1)*m2+T2]
    return X
def types(A,m1,m2): return [(a,c1,c2) for a in range(A+1) for c1 in range(m1+1) for c2 in range(m2+1)]
def g(C,t):
    A,m2,Nlo,Nhi,mua,mu1,mu2,la,l1,l2,nu,beta=C; a,c1,c2=t; n=a+c1+c2
    return mua*a*n+mu1*c1*n+mu2*c2*n-la*a-l1*c1-l2*c2+nu*(1 if a>=1 else 0)
def margin(v,k,b,C,e,N):
    A,m2=C[0],C[1]; m1=k-A-m2; T2=e-m1; X=coefs(v,k,b,A,m1,m2,T2)
    _,_,_,_,mua,mu1,mu2,la,l1,l2,nu,beta=C
    rhs=mua*X[0]+mu1*X[1]+mu2*X[2]-la*X[3]-l1*X[4]-l2*X[5]+nu*N
    return (b-1)*beta-rhs
def solve(v,k,b,A,e,m1,m2,T2,Ns,usenu):
    # vars: mua mu1 mu2 la l1 l2 nu beta t
    X=coefs(v,k,b,A,m1,m2,T2); c=np.zeros(9); c[8]=-1; Aub=[];bub=[]
    for (a,c1,c2) in types(A,m1,m2):
        n=a+c1+c2; Aub.append([-a*n,-c1*n,-c2*n,a,c1,c2,-(1 if a>=1 else 0),1,0]); bub.append(0)
    for N in Ns:
        Aub.append([X[0],X[1],X[2],-X[3],-X[4],-X[5],N,-(b-1),1]); bub.append(0)
    Aub.append([1,1,1,0,0,0,0,0,0]); bub.append(1)
    nb=(-1e3,1e3) if usenu else (0,0)
    r=linprog(c,A_ub=Aub,b_ub=bub,bounds=[(0,None)]*3+[(-1e3,1e3)]*3+[nb,(-1e6,1e6),(None,1e3)],method='highs')
    if r.status!=0 or -r.fun<=1e-9: return None
    x=r.x
    for D in [1,2,3,4,5,6,8,10,12,16,20,24,30,40,50,60,100,120,200,500,1000,10**4,10**5]:
        mu=[max(0,round(x[i]*D)) for i in range(3)]; l=[round(x[i]*D) for i in range(3,7)]
        C=[A,m2,min(Ns),max(Ns)]+mu+l+[0]
        C[11]=min(g(C,t) for t in types(A,m1,m2))
        if all(margin(v,k,b,C,e,N)>0 for N in range(min(Ns),max(Ns)+1)): return C
    return None
def cover(v,k,b,A,e,m1,m2,T2,Ns):
    C=solve(v,k,b,A,e,m1,m2,T2,[Ns[0],Ns[-1]],False) or solve(v,k,b,A,e,m1,m2,T2,[Ns[0],Ns[-1]],True)
    if C: return [C]
    if len(Ns)==1: raise Exception(f"no cert4 {(v,k,b,A,e,m2,Ns)}")
    m=len(Ns)//2
    return cover(v,k,b,A,e,m1,m2,T2,Ns[:m])+cover(v,k,b,A,e,m1,m2,T2,Ns[m:])
def check(v,k,b,C,e):
    A,m2,Nlo,Nhi=C[:4]; m1=k-A-m2
    assert all(C[11]<=g(C,t) for t in types(A,m1,m2))
    assert all(margin(v,k,b,C,e,N)>0 for N in range(Nlo,Nhi+1))
if __name__=='__main__':
    v,k,b=48,13,18
    cells=[(3,10),(3,11)]
    out=[]
    for A,e in cells:
        for (m1,m2,T2) in profiles(k,A,e):
            cs=cover(v,k,b,A,e,m1,m2,T2,list(range(b)))
            for C in cs:
                if C[1]==0: C[6]=0; C[9]=0   # no class-2 points: these multipliers are irrelevant
                check(v,k,b,C,e)
            # all e of the cell: the same cert need only work at this e
            print((A,e,m1,m2,T2),cs)
            out+= [[e]+C for C in cs]
    base=json.load(open('certs_extra.json'))['48,13,18']
    al=[[1,12,42],[2,11,42],[3,12,42]]
    json.dump({'48,13,18':{'v':v,'k':k,'b':b,'r0':base['r0'],'al':al,'certs':base['certs'],'certs4':out}},open('certs4.json','w'),indent=0)
