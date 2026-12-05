import json,sys
from local_ip import test_case, params
live=json.load(open('../live/live_t2.json'))
bad=[];n=0
items=sorted(live.values(), key=lambda r:(params(r['v'],r['k'],r['U'])[2], r['v']))
for r in items:
    v,k,U=r['v'],r['k'],r['U']
    r0,s0,E,_=params(v,k,U)
    if E>int(sys.argv[1]) or v-E<1: continue
    res,info=test_case(v,k,U); n+=1
    if res!='SURVIVES': bad.append((v,k,U,res)); print('BAD',v,k,U,res,flush=True)
print('tested',n,'bad',bad)
