#!/usr/bin/env python3
"""Per-point local model solved with HiGHS (scipy.milp) -- an independent solver check of the CP-SAT per-point model.
Same relaxation as local_ip.py (no symmetry breaking; optionally without the upper cross bound).
Unknown/non-optimal status counts as feasible (conservative)."""
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
def params(v,k,b):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); return r0,s0,b*k-v*r0,(k-1)*b*k-v*(v-1)
def feasible(v,k,b,l,e,cross_upper=True,agg_low=False,agg_non=False,lp=False):
    r0,s0,E,St=params(v,k,b); h=k-1-l
    if (h==0 and e>0) or (h>0 and (e<h or e>E)): return False
    # variables: ex_y (h) | M[y][n] y<k, n=1..k | c_n n=1..k
    nex=h; nM=k*k; nc=k; N=nex+nM+nc
    iM=lambda y,n: nex+y*k+(n-1); ic=lambda n: nex+nM+(n-1)
    rows=[];lo=[];hi=[]
    def add(d,a,bb):
        r=np.zeros(N)
        for i,x in d.items(): r[i]+=x
        rows.append(r);lo.append(a);hi.append(bb)
    for y in range(k):
        exi=(y-(1+l)) if y>=1+l else None
        d={iM(y,n):1 for n in range(1,k+1)}
        if exi is not None: d[exi]=-1
        add(d,r0-1,r0-1)
        if (exi is None and agg_low) or (exi is not None and agg_non): continue
        d={iM(y,n):n-1 for n in range(2,k+1)}
        if exi is not None: d[exi]=-(k-1)
        add(d,-np.inf,s0)
    if agg_low:  # pooled repeat budget over the low points of B0
        add({iM(y,n):n-1 for y in range(1+l) for n in range(2,k+1)},-np.inf,s0*(1+l))
    if agg_non and h:  # pooled repeat budget over the non-low points of B0
        d={iM(y,n):n-1 for y in range(1+l,k) for n in range(2,k+1)}
        for i in range(h): d[i]=-(k-1)
        add(d,-np.inf,s0*h)
    for n in range(1,k+1):
        d={iM(y,n):1 for y in range(k)}; d[ic(n)]=-n; add(d,0,0)
    add({ic(n):1 for n in range(1,k+1)},0,b-1)
    if h: add({i:1 for i in range(h)},e,e)
    cr={ic(n):n*(k-n) for n in range(1,k)}
    add(cr,k*(v-k),np.inf)
    if cross_upper:
        SB0=k*s0+(k-1)*e   # sum of s_y over B0
        add(cr,-np.inf,k*(v-k)+St-SB0)
    lb=np.zeros(N); ub=np.full(N,float(b+E+r0)); lb[:nex]=1; ub[:nex]=max(e,1)
    res=milp(np.zeros(N),constraints=LinearConstraint(np.array(rows),lo,hi),integrality=(np.zeros(N) if lp else np.ones(N)),bounds=Bounds(lb,ub),options={'time_limit':60})
    return res.status!=2
if __name__=='__main__':
    v,k,b,Am=map(int,sys.argv[1:5]); cu=(len(sys.argv)<6 or sys.argv[5]!='nocross')
    r0,s0,E,St=params(v,k,b)
    for A in range(1,Am+1):
        h=k-A; es=[0] if h==0 else range(h,E+1)
        ok=[e for e in es if feasible(v,k,b,A-1,e,cu)]
        print(A,'per-point MILP feasible e:',(ok[0],ok[-1],len(ok)) if ok else [],flush=True)
