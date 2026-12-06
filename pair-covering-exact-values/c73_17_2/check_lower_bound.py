#!/usr/bin/env python3
"""Standalone check (pure Python, no solver) that C(73,17,2) >= 23, i.e. no 22 blocks of size 17 cover all pairs of 73 points.
Follows PROOF.md step by step; every inequality used there is re-derived here by exhaustive integer enumeration.
"""
from functools import lru_cache
v,k,b=73,17,22
r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); E=b*k-v*r0
assert (r0,s0,E)==(5,8,9)
print(f"Step 1: min degree r0={r0}, low-point excess s0={s0}, total degree excess E={E}, so >= {v-E} low points, <= {E} non-low points")
NB=b-1   # other blocks
def lemma_possible(A):
    """Block B0 with A low points (degree 5) and h=k-A non-low ones (degree>=6).
    a_j,c_j = low / non-low points of B0 in other block j (0<=a_j<=A, 0<=c_j<=h).
    sum a_j = 4A ; sum c_j >= 5h (each non-low point has >= 5 other blocks);
    low points: sum_j a_j*(a_j+c_j) <= 12A  (each low point's 4 other blocks hold <= 8 repeats of B0-pairs).
    Return True if some (a_j,c_j) list satisfies all three."""
    h=k-A; need_c=5*h
    # DP over the 21 blocks: state (sum a, sum c capped at need_c) -> min sum a(a+c)
    best={(0,0):0}
    for _ in range(NB):
        nb={}
        for (sa,sc),val in best.items():
            for a in range(0,A+1):
                if sa+a>4*A: break
                for c in range(0,h+1):
                    key=(sa+a,min(need_c,sc+c)); w=val+a*(a+c)
                    if w<nb.get(key,10**9): nb[key]=w
        best=nb
    m=best.get((4*A,need_c))
    return m is not None and m<=12*A, m
print("Step 2 (local lemma): a block through a low point cannot contain A low points for A>=14")
for A in range(1,k+1):
    ok,m=lemma_possible(A)
    if A>=12: print(f"  A={A:2d} low, h={k-A} non-low: min sum a(a+c) = {m}, limit {12*A} -> {'possible' if ok else 'IMPOSSIBLE'}")
    if A>=14: assert not ok
hmin=min(k-A for A in range(1,k+1) if lemma_possible(A)[0])
print(f"  => every block through a low point has >= {hmin} non-low points")
need=r0*hmin; have=E+s0
print(f"Step 3: a low point's {r0} blocks need >= {need} non-low slots; at most {E} non-low points + {s0} repeated slots = {have}")
assert need>have
print("RESULT: contradiction => C(73,17,2) >= 23; with the 23-block design (Franco Atzeni), C(73,17,2) = 23")
