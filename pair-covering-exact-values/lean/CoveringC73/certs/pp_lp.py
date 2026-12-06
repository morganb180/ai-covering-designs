"""Convex-hull LP for the class-pooled per-point system (F4).
Classes: low (size A, t=0) and non-low classes (m_i, T_i), where T_i = sum of t over class i.
Constraints over b-1 blocks with integer types tau=(a,c_1..):
  sum tau_i = m_i(r0-1) + T_i ;  sum tau_i (n-1) <= m_i s0 + (k-1) T_i.
LP feasible over conv(types)  <=>  no Lagrangian certificate exists."""
import itertools, numpy as np
from scipy.optimize import linprog
def params(v,k,b):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); return r0,s0,b*k-v*r0
def lp(v,k,b,classes):
    r0,s0,E=params(v,k,b)
    sizes=[m for m,T in classes]
    tgt=[m*(r0-1)+T for m,T in classes]; bud=[m*s0+(k-1)*T for m,T in classes]
    types=list(itertools.product(*[range(s+1) for s in sizes]))
    n=len(types); C=len(classes)
    Aeq=[[1]*n]+[[t[i] for t in types] for i in range(C)]; beq=[b-1]+tgt
    Aub=[[t[i]*(sum(t)-1) if sum(t)>0 else 0 for t in types] for i in range(C)]
    r=linprog(np.zeros(n),A_ub=Aub,b_ub=bud,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs')
    return r.status==0
if __name__=='__main__':
    v,k,b=48,13,18; A=3
    for e,cls in [(10,[(3,0),(10,10)]),(11,[(3,0),(9,9),(1,2)]),(12,[(3,0),(9,9),(1,3)]),(12,[(3,0),(8,8),(2,4)])]:
        print(e,cls,'LP feasible' if lp(v,k,b,cls) else 'LP INFEASIBLE')
    print('pooled-two-class same as above for e=10; e=11 with lumped nonlow:',lp(v,k,b,[(3,0),(10,11)]))
