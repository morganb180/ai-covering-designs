import sys, numpy as np
from scipy.optimize import linprog
CASES=[(73,17,22),(36,10,17),(46,13,16),(52,14,18),(56,15,18),(66,18,17),(69,19,17),(80,22,17),(67,18,18),(70,15,27),(73,13,38),(62,17,17),(65,14,27)]
def params(v,k,b):
    r0=-(-(v-1)//(k-1)); s0=r0*(k-1)-(v-1); E=b*k-v*r0; R=s0+r0-1
    return r0,s0,E,R
def lagr(v,k,b,A,e):
    r0,s0,E,R=params(v,k,b); h=k-A
    # vars: mu1, mu2, la, lc, beta ; maximize (b-1)beta - (mu1*A*R + mu2*k*(R+e) - la*(r0-1)*A - lc*((r0-1)*h+e))
    c=-np.array([-A*R, -k*(R+e), (r0-1)*A, (r0-1)*h+e, b-1],float)
    Aub=[];bub=[]
    for a in range(A+1):
        for cc in range(h+1):
            n=a+cc
            # beta - mu1 a n - mu2 n^2 + la a + lc cc <= 0
            Aub.append([-a*n,-n*n,a,cc,1]);bub.append(0)
    bounds=[(0,None),(0,None),(-1e4,1e4),(-1e4,1e4),(-1e7,1e7)]
    # normalization to keep bounded: mu1+mu2<=1
    Aub.append([1,1,0,0,0]);bub.append(1)
    r=linprog(c,A_ub=Aub,b_ub=bub,bounds=bounds,method='highs')
    return -r.fun, r.x
if __name__=='__main__':
    for (v,k,b) in CASES:
        r0,s0,E,R=params(v,k,b)
        feas={}
        for A in range(1,k+1):
            h=k-A
            es=[0] if h==0 else range(h,E+1)
            feas[A]=[e for e in es if lagr(v,k,b,A,e)[0]<=1e-7]
        print((v,k,b),f"r0={r0} s0={s0} E={E}", {A:(f[0],f[-1],len(f)) if f else None for A,f in feas.items() if len(f)!=len(list([0] if k==A else range(k-A,E+1)))}, flush=True)
