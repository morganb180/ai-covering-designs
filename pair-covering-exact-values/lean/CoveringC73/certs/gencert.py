"""Generate integer Lagrangian certificates for the local lemma and the allowed table for F3.
Output: certs.json  {case: {"al": [[A,elo,ehi],...], "certs": [[A,m1,m2,la,lc,beta],...], "e_ranges": [...]}}"""
import json, numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from lagr import params, CASES
from f3 import f3_check

def margin(v,k,b,A,e,m1,m2,la,lc,beta):
    r0,s0,E,R=params(v,k,b); h=k-A
    rhs=m1*(A*k*r0-A*v)+m2*(k*(k*r0+e)-k*v)-la*(r0*A-A)-lc*(r0*h+e-h)
    return (b-1)*beta-rhs
def box_min(k,A,m1,m2,la,lc):
    h=k-A
    return min(m1*a*(a+c)+m2*(a+c)**2-la*a-lc*c for a in range(A+1) for c in range(h+1))
def lp_range(v,k,b,A,es):
    """maximize t s.t. margin(e)>=t for e in es (endpoints suffice by linearity), m1+m2<=1"""
    r0,s0,E,R=params(v,k,b); h=k-A
    # vars m1,m2,la,lc,beta,t ; maximize t
    nv=6; c=np.zeros(nv); c[5]=-1
    Aub=[];bub=[]
    for a in range(A+1):
        for cc in range(h+1):
            n=a+cc; Aub.append([-a*n,-n*n,a,cc,1,0]); bub.append(0)
    for e in es:
        # t - margin(e) <= 0 ; margin = (b-1)beta - m1*X1 - m2*X2(e) + la*X3 + lc*X4(e)
        X1=A*k*r0-A*v; X2=k*(k*r0+e)-k*v; X3=r0*A-A; X4=r0*h+e-h
        Aub.append([X1,X2,-X3,-X4,-(b-1),1]); bub.append(0)
    Aub.append([1,1,0,0,0,0]); bub.append(1)
    bounds=[(0,None),(0,None),(-1e3,1e3),(-1e3,1e3),(-1e6,1e6),(None,1e3)]
    r=linprog(c,A_ub=Aub,b_ub=bub,bounds=bounds,method='highs')
    if r.status!=0: return None
    return -r.fun, r.x
def integerize(v,k,b,A,es,x):
    for D in [1,2,3,4,5,6,8,10,12,16,20,24,30,40,50,60,100,120,200,500,1000,10**4,10**5,10**6]:
        m1=max(0,round(x[0]*D)); m2=max(0,round(x[1]*D)); la=round(x[2]*D); lc=round(x[3]*D)
        beta=box_min(k,A,m1,m2,la,lc)
        if all(margin(v,k,b,A,e,m1,m2,la,lc,beta)>0 for e in es):
            return [A,m1,m2,la,lc,beta]
    return None
def cover_range(v,k,b,A,es):
    """return list of certs covering all e in es (consecutive list)"""
    if not es: return []
    res=lp_range(v,k,b,A,[es[0],es[-1]])
    if res and res[0]>1e-9:
        cert=integerize(v,k,b,A,es,res[1])
        if cert: return [cert]
    if len(es)==1: raise Exception(f"no cert {v,k,b,A,es}")
    m=len(es)//2
    return cover_range(v,k,b,A,es[:m])+cover_range(v,k,b,A,es[m:])
def lp_feasible(v,k,b,A,e):
    res=lp_range(v,k,b,A,[e]); return not(res and res[0]>1e-9)
def run(cases, outfile):
  out={}
  for (v,k,b) in cases:
      r0,s0,E,R=params(v,k,b)
      al=[];certs=[]
      for A in range(1,k+1):
          h=k-A; es=list(range(h,E+1))
          feas=[e for e in es if lp_feasible(v,k,b,A,e)]
          if feas:
              lo,hi=feas[0],feas[-1]; al.append([A,lo,hi])
              certs+=cover_range(v,k,b,A,[e for e in es if e<lo])
              certs+=cover_range(v,k,b,A,[e for e in es if e>hi])
          else:
              certs+=cover_range(v,k,b,A,es)
      iv={A:(lo,hi) for A,lo,hi in al}
      surv=f3_check(v,k,b,iv)
      # exact re-verification of every cert, and coverage
      for A in range(1,k+1):
          for e in range(k-A,E+1):
              ok=any(t[0]==A and t[1]<=e<=t[2] for t in al) or any(c[0]==A and box_min(k,A,*c[1:5])>=c[5] and margin(v,k,b,A,e,*c[1:]) >0 for c in certs)
              assert ok,(v,k,b,A,e)
      print((v,k,b),"r0",r0,"s0",s0,"E",E,"allowed",al,"#certs",len(certs),"F3 surv",surv,flush=True)
      out[f"{v},{k},{b}"]={"v":v,"k":k,"b":b,"r0":r0,"s0":s0,"E":E,"al":al,"certs":certs}
  json.dump(out,open(outfile,'w'),indent=1)

if __name__=="__main__":
    import sys
    if len(sys.argv)>1 and sys.argv[1]=="--extra":
        run([(48,13,18)],'certs_extra.json')
    else:
        run(CASES,'certs.json')
