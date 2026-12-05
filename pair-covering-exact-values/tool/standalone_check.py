#!/usr/bin/env python3
"""Standalone pure-Python check (no solver) that b blocks of size k cannot cover all pairs of v points.
Third, independent implementation (exhaustive DP + exhaustive knapsack). Uses only:
 F1 degrees d>=r0, excess s=d(k-1)-(v-1); low: d=r0, s=s0; sum of (d-r0) = E = bk - v r0.
 F2 block B0 through a low point with A low points and h=k-A non-low points of total extra degree e (each >=1):
    other blocks j: a_j low / c_j non-low points of B0, 0<=a_j<=A, 0<=c_j<=h, at most b-1 blocks,
    sum a_j=(r0-1)A, sum c_j=(r0-1)h+e, and  sum a_j(a_j+c_j-1) <= s0*A  (repeats at low points).
 F2b and  sum n_j(n_j-1) <= k*s0+(k-1)e  (all repeats inside B0, n_j=a_j+c_j) -- equivalent to covering B0 x outside pairs.
 F3 the r0 blocks through a low point hold v-1+s0 slots covering all v-1 other points.
"""
import sys
def main(v,k,b,verbose=True,exclude=()):
    # exclude: iterable of (A,e) cells proved infeasible by an external argument (e.g. perpoint_dp.py); default none
    exclude=set(exclude)
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); E=b*k-v*r0
    if verbose: print(f"C({v},{k},2), b={b}: r0={r0} s0={s0} E={E}; >= {v-E} low points")
    assert 2<=k<=v and 0<=E<v   # domain of the method (paper, Section 2)
    NB=b-1; feas={}
    for A in range(1,k+1):
        h=k-A; SA=(r0-1)*A
        cmax=(r0-1)*h+(E if h else 0)
        # DP: state (sum a, sum c) -> Pareto set of (low repeat cost, total repeat cost)
        best={(0,0):{(0,0)}}
        for _ in range(NB):
            nb={}
            for (sa,sc),fr in best.items():
                for a in range(0,min(A,SA-sa)+1):
                    for c in range(0,min(h,cmax-sc)+1):
                        n=a+c; key=(sa+a,sc+c); S=nb.setdefault(key,set())
                        for (p,q) in fr: S.add((p+a*(n-1),q+n*(n-1)))
            for key,S in nb.items():   # prune to Pareto front
                pts=sorted(S); out=[]; mq=1<<60
                for p,q in pts:
                    if q<mq: out.append((p,q)); mq=q
                nb[key]=set(out)
            best=nb
        es=[0] if h==0 else range(h,E+1)
        feas[A]=[e for e in es if any(p<=s0*A and q<=k*s0+(k-1)*e for (p,q) in best.get((SA,(r0-1)*h+e),()))]
        for (A_,e_) in exclude:
            if A_==A:
                assert e_ in feas[A], f'excluded cell {(A_,e_)} was not DP-feasible'
                feas[A]=[e for e in feas[A] if e!=e_]
        if verbose and feas[A]!=list(es): print(f"  A={A:2d} low/{h:2d} non-low: possible e = {feas[A] if len(feas[A])<12 else str(feas[A][:3])+'..'+str(feas[A][-1])}")
    surv=[]
    for L in range(v-E,v+1):
        H=v-L
        if H>E or (H==0 and E>0): continue
        maxdup=max(0,E-(H-1)) if H else 0
        # exact knapsack over r0 blocks: states (sum(A-1), sum e)
        st={(0,0)}
        for _ in range(r0):
            st={(x+A-1,y+e) for (x,y) in st for A in feas for e in feas[A] if x+A-1<=L-1+s0 and y+e<=E+s0*maxdup}
        def ok(s):
            low,se=s
            if not (L-1<=low<=L-1+s0): return False
            dupH=L-1+s0-low
            if dupH>0 and H==0: return False
            return E+dupH<=se<=E+dupH*maxdup
        if any(ok(s) for s in st): surv.append(L)
    if verbose: print("  surviving L:",surv); print("RESULT:", f"IMPOSSIBLE => C({v},{k},2) >= {b+1}" if not surv else "not ruled out")
    return not surv
if __name__=='__main__': main(*map(int,sys.argv[1:4]))
