"""Like pp_lp but splitting on N = #blocks with a>=1 (integer). Uses the pooled 2-class system from F2
(sum a = (r0-1)A, sum c = (r0-1)h+e, sum a n <= A(k r0 - v), sum n^2 <= k(k r0 - v + e)) plus optionally the
class constraint sum c(n-1) <= h s0 + (k-1) e."""
import itertools, numpy as np
from scipy.optimize import linprog
def params(v,k,b):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); return r0,s0,b*k-v*r0
def lp(v,k,b,A,e,N=None,cls=False):
    r0,s0,E=params(v,k,b); h=k-A
    types=[(a,c) for a in range(A+1) for c in range(h+1)]
    Aeq=[[1]*len(types),[a for a,c in types],[c for a,c in types]]; beq=[b-1,(r0-1)*A,(r0-1)*h+e]
    if N is not None: Aeq.append([1 if a>=1 else 0 for a,c in types]); beq.append(N)
    Aub=[[a*(a+c) for a,c in types],[(a+c)**2 for a,c in types]]; bub=[A*(k*r0-v),k*(k*r0-v+e)]
    if cls: Aub.append([c*(a+c-1) if a+c>0 else 0 for a,c in types]); bub.append(h*s0+(k-1)*e)
    r=linprog(np.zeros(len(types)),A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs')
    return r.status==0
v,k,b=48,13,18
for e in (10,11,12):
  for cls in (False,True):
    print(e,'cls' if cls else 'pooled','N feasible:',[N for N in range(b) if lp(v,k,b,3,e,N,cls)])
