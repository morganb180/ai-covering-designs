#!/usr/bin/env python3
"""Independent pair-coverage check: python3 verify_cover.py FILE v k [b]
Blocks are whitespace-separated integers, one block per line, points 0..v-1 or 1..v.
Checks: every block has at most k distinct points in range, number of blocks <= b, every pair covered."""
import sys,itertools
f,v,k=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); bmax=int(sys.argv[4]) if len(sys.argv)>4 else None
B=[sorted(set(map(int,l.split()))) for l in open(f) if l.strip()]
pts=sorted(set(x for b in B for x in b)); off=min(pts)
assert off in (0,1) and max(pts)-off<v, (off,max(pts))
B=[[x-off for x in b] for b in B]
assert all(len(b)<=k for b in B), "block too large"
cov=set()
for b in B: cov.update(itertools.combinations(b,2))
miss=v*(v-1)//2-len(cov)
ok = miss==0 and (bmax is None or len(B)<=bmax)
print(f"{f}: {len(B)} blocks, sizes {sorted(set(map(len,B)))}, points used {len(pts)}/{v}, pairs covered {len(cov)}/{v*(v-1)//2}, missing {miss} -> {'OK' if ok else 'FAIL'}")
sys.exit(0 if ok else 1)
