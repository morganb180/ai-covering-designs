#!/usr/bin/env python3
"""Ablation for the CP-SAT / MILP disagreement: which per-point constraints make the difference?
For C(58,16,2), b=17 and each A (low points in B0) list the feasible e under four variants of the local model."""
import sys, perpoint_milp as P
v,k,b=58,16,17
r0,s0,E,St=P.params(v,k,b)
variants=[("per-point (low & non-low)",dict()),("pooled low only",dict(agg_low=True)),("pooled non-low only",dict(agg_non=True)),("pooled low & non-low",dict(agg_low=True,agg_non=True))]
for A in range(1,8):
    h=k-A; es=range(h,E+1)
    row=[]
    for name,kw in variants:
        ok=[e for e in es if P.feasible(v,k,b,A-1,e,**kw)]
        row.append(f"{name}: {('min e=%d (%d values)'%(ok[0],len(ok))) if ok else 'none'}")
    print(f"A={A}: "+" | ".join(row),flush=True)
