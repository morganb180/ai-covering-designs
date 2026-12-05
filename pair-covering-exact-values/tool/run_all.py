import ast, json, sys, time
from local_ip import test_case, params
rows=[ast.literal_eval(l) for l in open('../../pair_gap1.txt').read().split('\n')[1:] if l]
rows.sort(key=lambda r:(params(r[0],r[1],r[2]-1)[2], r[0]))
out=open('results_gap1.jsonl','a')
done=set()
try:
    for l in open('results_gap1.jsonl'): done.add(tuple(json.loads(l)['vk']))
except: pass
for v,k,U,L,S in rows:
    if (v,k) in done: continue
    t=time.time()
    res,info=test_case(v,k,U-1)
    rec={'vk':[v,k],'U':U,'LB':L,'Sch':S,'b':U-1,'res':res,'info':info,'sec':round(time.time()-t,1)}
    print(rec,flush=True); out.write(json.dumps(rec)+'\n'); out.flush()
