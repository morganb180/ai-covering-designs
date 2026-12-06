import json,time
from local_ip import test_case
new=json.load(open('../live_gap1_new.json'))
out=open('results_live_new.jsonl','a')
for v,k,U,LB in new:
    if (v,k)==(41,9): continue
    t=time.time(); res,info=test_case(v,k,U-1)
    rec={'vk':[v,k],'U':U,'LB':LB,'b':U-1,'res':res,'info':info,'sec':round(time.time()-t,1)}
    print(rec,flush=True); out.write(json.dumps(rec)+'\n'); out.flush()
