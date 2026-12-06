import numpy as np, sys
from scipy.optimize import milp, LinearConstraint, Bounds
from lagr import params
def feasible(v,k,b,A,e):
    r0,s0,E,R=params(v,k,b); h=k-A
    types=[(a,c) for a in range(A+1) for c in range(h+1)]
    rows=[]; lo=[]; hi=[]
    rows.append([1]*len(types)); lo.append(b-1); hi.append(b-1)
    rows.append([a for a,c in types]); lo.append((r0-1)*A); hi.append((r0-1)*A)
    rows.append([c for a,c in types]); lo.append((r0-1)*h+e); hi.append((r0-1)*h+e)
    rows.append([a*(a+c) for a,c in types]); lo.append(-np.inf); hi.append(A*R)
    rows.append([(a+c)**2 for a,c in types]); lo.append(-np.inf); hi.append(k*(R+e))
    r=milp(np.zeros(len(types)),constraints=LinearConstraint(np.array(rows,float),lo,hi),integrality=np.ones(len(types)),bounds=Bounds(0,b-1))
    if r.status==0:
        return {types[i]:int(round(x)) for i,x in enumerate(r.x) if round(x)>0}
    return None
if __name__=='__main__':
    v,k,b,A,e=map(int,sys.argv[1:6]); print(feasible(v,k,b,A,e))
