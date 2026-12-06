#!/usr/bin/env python3
"""Compare the local-feasibility tables of the CP-SAT per-point model (local_ip.py) and the aggregated block-type DP
(standalone_check.py) for one case: print every A for which CP-SAT rules out some e that the DP allows."""
import sys
sys.path.insert(0,'.')
import local_ip
v,k,b=map(int,sys.argv[1:4]); Amax=int(sys.argv[4]) if len(sys.argv)>4 else 4
r0,s0,E,St=local_ip.params(v,k,b)
print(f"C({v},{k},2) b={b}: r0={r0} s0={s0} E={E} Stot={St}",flush=True)
for A in range(1,Amax+1):
    l=A-1;h=k-A
    es=[0] if h==0 else range(h,E+1)
    res={e:local_ip.local_feasible(v,k,b,l,e,timeout=20) for e in es}
    infeas=[e for e,r in res.items() if r is False]; unk=[e for e,r in res.items() if r is None]
    print(f"A={A}: CP infeasible e={infeas[:3]}..{infeas[-3:] if infeas else ''} ({len(infeas)} of {len(res)}), unknown={unk}",flush=True)
