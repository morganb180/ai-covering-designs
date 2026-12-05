#!/usr/bin/env python3
"""Try to derive an 18-block (62,17,2) covering from a known 18-block design on more points
by deleting points so that every block loses enough points (CP-SAT search over the deletion set)."""
import sys
from ortools.sat.python import cp_model
def load(f):
    B=[list(map(int,l.split())) for l in open(f) if l.strip()]
    return B
def attempt(f,v,K):
    B=load(f); pts=sorted(set(x for b in B for x in b)); need=v-62
    m=cp_model.CpModel(); x={p:m.NewBoolVar(f"x{p}") for p in pts}
    m.Add(sum(x.values())==need)
    for b in B: m.Add(sum(x[p] for p in b)>=len(b)-17)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=120; s.parameters.num_workers=8
    r=s.Solve(m); print(f,s.StatusName(r))
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        S={p for p in pts if s.Value(x[p])}
        keep=[p for p in pts if p not in S]; idx={p:i+1 for i,p in enumerate(keep)}
        out=[sorted(idx[p] for p in b if p not in S) for b in B]
        open('witness18_derived.txt','w').write('\n'.join(' '.join(map(str,b)) for b in out)+'\n')
        print('deleted',sorted(S)); return True
    return False
for f,v,K in [('../c66_18_2/witness18_doubled.txt',66,18),('../c69_19_2/witness18_perona.txt',69,19),('../c80_22_2/witness18_ljcr.txt',80,22)]:
    if attempt(f,v,K): break
