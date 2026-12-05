#!/usr/bin/env python3
"""Run a slice [lo,hi) of the sanity2 item list (same list/sort as sanity2.py) so the run can be parallelised."""
import json,sys
from local_ip import test_case, params
lo,hi=int(sys.argv[1]),int(sys.argv[2])
live=json.load(open('../live/live_t2.json'))
items=[r for r in live.values() if params(r['v'],r['k'],r['U'])[0] in (4,5,6) and r['v']-params(r['v'],r['k'],r['U'])[2]>=1]
items.sort(key=lambda r:(r['k'],r['v']))
print(len(items),lo,hi,flush=True)
for r in items[lo:hi]:
    v,k,U=r['v'],r['k'],r['U']
    res,info=test_case(v,k,U)
    print(v,k,U,r['LB'],res,'BAD' if res!='SURVIVES' else '',flush=True)
