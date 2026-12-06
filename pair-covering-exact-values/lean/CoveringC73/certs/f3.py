import json,sys
from lagr import params, lagr, CASES
INF=10**9
def f3_check(v,k,b,iv):
    """iv: dict A -> (elo,ehi) for allowed A (A in 1..k). Over-approx min/max DP. returns list of surviving L."""
    r0,s0,E,R=params(v,k,b)
    # mn[t][q], mx[t][q]
    Q=r0*(k-1)
    mn=[[INF]*(Q+1) for _ in range(r0+1)]; mx=[[-INF]*(Q+1) for _ in range(r0+1)]
    mn[0][0]=0; mx[0][0]=0
    for t in range(r0):
        for q in range(Q+1):
            if mn[t][q]>=INF: continue
            for A,(lo,hi) in iv.items():
                q2=q+A-1
                if q2>Q: continue
                mn[t+1][q2]=min(mn[t+1][q2],mn[t][q]+lo); mx[t+1][q2]=max(mx[t+1][q2],mx[t][q]+hi)
    surv=[]
    for L in range(max(v-E,1),v+1):
        H=v-L
        maxdup=max(0,E-(H-1)) if H else 0
        for q in range(L-1,min(L-1+s0,Q)+1):
            if mn[r0][q]>=INF: continue
            dupH=L-1+s0-q
            if dupH>0 and H==0: continue
            lo=E+dupH; hi=E+dupH*maxdup
            if mn[r0][q]<=hi and mx[r0][q]>=lo: surv.append((L,q)); 
    return surv
def lagr_intervals(v,k,b):
    r0,s0,E,R=params(v,k,b); iv={}
    for A in range(1,k+1):
        h=k-A; es=[0] if h==0 else list(range(h,E+1))
        f=[e for e in es if lagr(v,k,b,A,e)[0]<=1e-7]
        if f: iv[A]=(f[0],f[-1])
    return iv
if __name__=='__main__':
    out={}
    for c in CASES:
        iv=lagr_intervals(*c); s=f3_check(*c,iv)
        print(c, "surv", s[:10], len(s), flush=True); out[str(c)]=iv
    json.dump(out,open('lagr_iv.json','w'))
