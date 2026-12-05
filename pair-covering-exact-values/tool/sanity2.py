import json,sys
from local_ip import test_case, params
live=json.load(open('../live/live_t2.json'))
items=[r for r in live.values() if params(r['v'],r['k'],r['U'])[0] in (4,5,6) and r['v']-params(r['v'],r['k'],r['U'])[2]>=1]
items.sort(key=lambda r:(r['k'],r['v']))
print(len(items),flush=True)
for r in items:
    v,k,U=r['v'],r['k'],r['U']
    res,info=test_case(v,k,U)
    print(v,k,U,r['LB'],res,'BAD' if res!='SURVIVES' else '',flush=True)
