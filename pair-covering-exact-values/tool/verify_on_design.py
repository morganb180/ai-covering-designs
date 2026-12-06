#!/usr/bin/env python3
"""Sanity test of the local lemma's ingredients on a REAL covering design (b = its size).
For every block B0 that contains a minimum-degree point, checks the three facts used in the lemma
and that the block's low-point count A is one the lemma DP calls possible."""
import sys,itertools
from collections import Counter
def load(f): return [list(map(int,l.split())) for l in open(f) if l.strip()]
def lemma_possible(v,k,b,A):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); h=k-A; need_c=r0*h; NB=b-1
    best={(0,0):0}
    for _ in range(NB):
        nb={}
        for (sa,sc),val in best.items():
            for a in range(A+1):
                if sa+a>(r0-1)*A: break
                for c in range(h+1):
                    key=(sa+a,min(need_c,sc+c)); w=val+a*(a+c)
                    if w<nb.get(key,10**9): nb[key]=w
        best=nb
    m=best.get(((r0-1)*A,need_c)); return m is not None and m<=(r0-1+s0)*A
v,k=int(sys.argv[2]),int(sys.argv[3]); B=load(sys.argv[1]); b=len(B)
assert all(len(set(x))==k for x in B)
pairs={p for x in B for p in itertools.combinations(sorted(x),2)}; assert len(pairs)==v*(v-1)//2, "not a covering"
r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1)
deg=Counter(p for x in B for p in x); low={p for p in range(1,v+1) if deg[p]==r0}
print(f"design {sys.argv[1]}: v={v} k={k} b={b} r0={r0} s0={s0} low points={len(low)}")
tested=0;cache={}
for i,B0 in enumerate(B):
    S=set(B0)
    if not (S&low): continue
    A=len(S&low); tested+=1
    a=[len(set(x)&S&low) for j,x in enumerate(B) if j!=i]; c=[len((set(x)&S)-low) for j,x in enumerate(B) if j!=i]
    assert sum(a)==(r0-1)*A
    assert sum(c)>=r0*(k-A)
    assert sum(ai*(ai+ci) for ai,ci in zip(a,c))<=(r0-1+s0)*A
    if A not in cache: cache[A]=lemma_possible(v,k,b,A)
    assert cache[A], f"lemma DP wrongly forbids A={A}"
print(f"  {tested} blocks through low points: all facts hold, all A values {sorted(cache)} allowed by DP  -> OK")
