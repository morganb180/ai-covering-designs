#!/usr/bin/env python3
"""INDEPENDENT re-check (different model, different solver: scipy/HiGHS MILP, block-type counts).

Claim checked: no covering of all pairs of a v-set by b blocks of size k.
Facts (elementary; see PROOF.md of each case):
 (F1) pad blocks to exactly k points. Every degree d_y >= r0=ceil((v-1)/(k-1)); excess
      s_y = d_y(k-1)-(v-1) >= 0 equals sum_{z!=y}(lambda_yz - 1). E := bk - v*r0 = sum_y (d_y - r0).
      'low' point: d_y = r0, s_y = s0. At least v-E points are low.
 (F2) Fix a block B0 containing a low point x; it holds A low points (incl. x) and h=k-A non-low points of
      total degree-excess e (each >=1). For each other block j let a_j, c_j = #low / #non-low points of B0 in it.
      sum a_j = A(r0-1); sum c_j = h(r0-1)+e;  at most b-1 such blocks.
      Over-coverage inside B0 at low points:      sum a_j (a_j+c_j-1) <= A*s0
      Over-coverage inside B0 at non-low points:  sum c_j (a_j+c_j-1) <= h*s0 + (k-1)e
      Pairs B0 x (V-B0):                          sum n_j(k-n_j) >= k(v-k),  n_j=a_j+c_j
 (F3) The r0 blocks through a low point x cover V-{x} with total multiplicity v-1+s0.
"""
import sys, itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

def block_possible(v,k,b,A,h,e):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1)
    types=[(a,c) for a in range(A+1) for c in range(h+1) if 1<=a+c<=k]
    n=len(types)
    rows=[];lo=[];hi=[]
    def add(coef,l,u): rows.append(coef);lo.append(l);hi.append(u)
    add([1]*n,0,b-1)
    add([a for a,c in types],A*(r0-1),A*(r0-1))
    add([c for a,c in types],h*(r0-1)+e,h*(r0-1)+e)
    add([a*(a+c-1) for a,c in types],-np.inf,A*s0)
    add([c*(a+c-1) for a,c in types],-np.inf,h*s0+(k-1)*e)
    add([(a+c)*(k-a-c) for a,c in types],k*(v-k),np.inf)
    res=milp(c=np.zeros(n),constraints=LinearConstraint(np.array(rows,float),lo,hi),
             integrality=np.ones(n),bounds=Bounds(0,b))
    return res.status!=2   # 2 = infeasible; anything else counted as possible (conservative)

def main(v,k,b):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); E=b*k-v*r0
    print(f"v={v} k={k} b={b}: r0={r0} s0={s0} E={E}; at least {v-E} low points")
    assert E>=0 and v-E>=1
    ok={}
    for A in range(1,k+1):
        h=k-A
        es=[0] if h==0 else range(h,E+1)
        ok[A]=[e for e in es if block_possible(v,k,b,A,h,e)]
        print(f"  block through a low point with {A} low / {h} non-low points: possible excess e in {ok[A]}")
    survivors=[]
    for L in range(max(1,v-E),v+1):
        H=v-L
        if H>E or (H==0 and E>0): continue
        # choose r0 block types (A_i,e_i); low multiplicity sum (A_i-1) in [L-1,L-1+s0];
        # non-low multiplicity sum h_i = (v-1+s0) - sum(A_i-1); duplicates of non-low = sum h_i - H in [0,s0]
        # excess sum >= E + dupH  (each duplicated non-low point has excess >=1)
        opts=[(A,e) for A in ok for e in ok[A]]
        # minimal excess for each A
        mins={}
        for A,e in opts: mins[A]=min(mins.get(A,10**9),e)
        found=False
        for combo in itertools.combinations_with_replacement(sorted(mins),r0):
            low=sum(A-1 for A in combo)
            if not (L-1<=low<=L-1+s0): continue
            dupH=(L-1+s0)-low
            if dupH>0 and H==0: continue
            # max excess total available: E + dupH*(E-(H-1)); min needed: sum of mins
            if sum(mins[A] for A in combo) <= E+dupH*max(0,E-(H-1)) and E+dupH <= sum(max(e for (AA,e) in opts if AA==A) for A in combo):
                found=True;break
        if found: survivors.append(L)
    print("  surviving numbers of low points:",survivors)
    print("RESULT:", f"no covering with {b} blocks => C({v},{k},2) >= {b+1}" if not survivors else "not ruled out by this check")
    return not survivors

if __name__=='__main__':
    main(*map(int,sys.argv[1:4]))
