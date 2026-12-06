#!/usr/bin/env python3
"""Solver-free lower-bound check for a case whose local tables need the per-point model.
Step 1: for each listed cell (A,e) run perpoint_dp.py's exhaustive decision procedure and REQUIRE that the cell is infeasible
        (the process exits with status 1 and a loud message if any cell is not proved infeasible).
Step 2: only then run the pooled DP (standalone_check) with exactly those cells removed from Feas(A).
Usage: python3 promoted_check.py v k b A:e [A:e ...]        e.g.  python3 promoted_check.py 48 13 18 3:11 3:12
No saved logs are used; nothing is assumed."""
import sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import perpoint_dp, standalone_check
v,k,b=map(int,sys.argv[1:4]); ex=[tuple(map(int,a.split(':'))) for a in sys.argv[4:]]
t0=time.time()
for A,e in ex:
    t1=time.time(); feas=perpoint_dp.cell_feasible(v,k,b,A,e)
    print(f"perpoint_dp: C({v},{k},2) b={b} cell (A,e)=({A},{e}): {'FEASIBLE' if feas else 'INFEASIBLE (proved)'}  [{time.time()-t1:.0f}s]",flush=True)
    if feas:
        print(f"FAIL: cell ({A},{e}) is NOT proved infeasible; refusing to exclude it",file=sys.stderr); sys.exit(1)
print('all listed cells proved infeasible; running the pooled DP with these cells excluded')
ok=standalone_check.main(v,k,b,verbose=True,exclude=ex)
print('SOLVER-FREE RESULT:', f'C({v},{k},2) >= {b+1}' if ok else 'not ruled out',f'[total {time.time()-t0:.0f}s]')
sys.exit(0 if ok else 1)
