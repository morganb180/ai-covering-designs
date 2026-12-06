#!/usr/bin/env python3
"""Generalised Ball (degree-counting + local block) test for ruling out b blocks in C(v,k,2).

Setting: suppose a covering with b blocks exists. Pad blocks to exactly k points (v>=k).
 degree d_y >= r0 = ceil((v-1)/(k-1)); excess s_y = d_y(k-1)-(v-1) >= 0 = sum over z!=y of (lambda_yz - 1).
 E = b*k - v*r0 = total degree excess over r0.  'low' point: d_y = r0 (excess s0 = r0(k-1)-(v-1)).
Local IP for a block B0 containing a low point x with l further low points and total degree-excess e
on its remaining k-1-l points:
 other blocks j (b-1 of them) meet B0 in n_j points; incidence counts m[y][n] = #other blocks of size-n
 intersection through y.   sum_n m[y][n] = d_y - 1 ;  sum_n m[y][n](n-1) <= s_y  (inner over-coverage at y)
 sum_y m[y][n] = n*c_n ; sum_n c_n <= b-1.
 outside points: cross = sum_j n_j(k-n_j) <= k(v-k) + S_out  where S_out = S_tot - sum_{y in B0} s_y
 (each outside z sees B0 points sum_{j∋z} n_j <= k + s_z times).
Global: knapsack over the r0 blocks through x.
"""
import sys, math
from functools import lru_cache
from ortools.sat.python import cp_model

def params(v,k,b):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); E=b*k-v*r0
    Stot=(k-1)*b*k - v*(v-1)
    return r0,s0,E,Stot

def local_feasible(v,k,b,l,e,timeout=10.0,use_cross_upper=True,per_point=True):
    """Is there a block B0 = {x (low)} + l low + (k-1-l) non-low points with total extra degree e?"""
    r0,s0,E,Stot=params(v,k,b)
    h=k-1-l
    if h==0 and e>0: return False
    if h>0 and e<h: return False
    if e>E: return False
    m=cp_model.CpModel()
    npts=k
    # degrees
    ex=[0]*(1+l)+[m.NewIntVar(1,e,f'e{i}') for i in range(h)]
    if h: m.Add(sum(ex[1+l:])==e)
    # symmetry: nonincreasing excess among non-low
    for i in range(1+l,npts-1): m.Add(ex[i]>=ex[i+1])
    c=[m.NewIntVar(0,b-1,f'c{n}') for n in range(k+1)]  # c[0] unused
    m.Add(c[0]==0)
    m.Add(sum(c[1:])<=b-1)
    M=[[m.NewIntVar(0,r0+E,f'm{y}_{n}') for n in range(k+1)] for y in range(npts)]
    sy=[]
    for y in range(npts):
        m.Add(M[y][0]==0)
        d=r0+ex[y]
        m.Add(sum(M[y][1:])==d-1)
        s=s0+(k-1)*ex[y]
        sy.append(s)
        m.Add(sum(M[y][n]*(n-1) for n in range(2,k+1))<=s)
    for n in range(1,k+1):
        m.Add(sum(M[y][n] for y in range(npts))==n*c[n])
    # outside-point aggregate bound
    cross=sum(c[n]*n*(k-n) for n in range(1,k+1))
    SB0=sum(sy)
    if use_cross_upper: m.Add(cross <= k*(v-k) + Stot - SB0)
    # and cross must be >= k(v-k) (each pair B0 x outside covered)  -- implied but add
    m.Add(cross >= k*(v-k))
    sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=timeout; sol.parameters.num_workers=8
    st=sol.Solve(m)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE): return True
    if st==cp_model.INFEASIBLE: return False
    return None  # unknown -> treat as feasible

def test_case(v,k,b,verbose=False):
    r0,s0,E,Stot=params(v,k,b)
    if E<0: return 'IMPOSSIBLE_BY_DEGREE', {}
    Lmin=max(1,v-E)
    if v-E<1: return 'NO_FORCED_LOW', {}
    # local table
    cache={}
    def ok(l,e):
        if (l,e) not in cache:
            r=local_feasible(v,k,b,l,e)
            cache[(l,e)]= (r is not False)
        return cache[(l,e)]
    survivors=[]
    for L in range(Lmin,v+1):
        # non-low points: v-L, each excess>=1, total E
        H=v-L
        if H>E or (H==0 and E>0): continue
        maxdupex = max(0,E-(H-1)) if H>0 else 0
        # knapsack over r0 blocks: states (sum l, sum e)
        lo_l, hi_l = L-1, L-1+s0
        hi_e = E + s0*maxdupex
        states={(0,0)}
        for i in range(r0):
            ns=set()
            for (a,bb) in states:
                for l in range(0,k):
                    if a+l>hi_l: break
                    hh=k-1-l
                    emin = hh  # each non-low >=1
                    for e in range(emin, min(hi_e-bb, E*(hh>0) if hh else 0)+1):
                        if hh==0 and e>0: break
                        if ok(l,e): ns.add((a+l,bb+e))
            states=ns
        def endok(s):
            sl,se=s
            if not (lo_l<=sl<=hi_l): return False
            dupH=(L-1+s0)-sl          # duplicate incidences landing on non-low points
            if dupH>0 and H==0: return False
            return E+dupH <= se <= E+dupH*maxdupex
        feas=[s for s in states if endok(s)]
        if verbose: print(f'  L={L}: {"possible" if feas else "IMPOSSIBLE"}',flush=True)
        if feas: survivors.append(L)
    return ('RULED_OUT' if not survivors else 'SURVIVES'), {'survivors':survivors,'r0':r0,'s0':s0,'E':E}

if __name__=='__main__':
    v,k,b=map(int,sys.argv[1:4])
    print(params(v,k,b))
    print(test_case(v,k,b,verbose=True))
