#!/usr/bin/env python3
"""List (A,e) cells where the pooled model (DP/MILP) is feasible but the per-point model (HiGHS) is infeasible."""
import sys, perpoint_milp as P
v,k,b=map(int,sys.argv[1:4]); r0,s0,E,St=P.params(v,k,b)
cells=[]
for A in range(1,k+1):
    h=k-A; es=[0] if h==0 else range(h,E+1)
    for e in es:
        if P.feasible(v,k,b,A-1,e,True,True,True):          # pooled feasible
            if not P.feasible(v,k,b,A-1,e,True):             # per-point infeasible
                cells.append((A,e))
print(v,k,b,'differing cells (A,e):',cells,flush=True)
