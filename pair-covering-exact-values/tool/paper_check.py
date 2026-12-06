#!/usr/bin/env python3
"""Evaluate every theorem of Todorov (Combinatorica 9 (1989) 217-225) and Bryant et al. (Combinatorica 31 (2011) 507-528)
that bounds C(v,k,2) from below, on our cases. Exact integer arithmetic."""
from fractions import Fraction as F
from math import ceil, isqrt
def ceil_div(a,b): return -(-a//b)
cases=[(36,10,18),(46,13,17),(52,14,19),(56,15,19),(62,17,18),(65,14,28),(66,18,18),(67,18,19),(69,19,18),(70,15,28),(73,13,39),(73,17,23),(80,22,18),(48,13,19),(81,21,20),(91,25,18)]
def L(v,k): return ceil_div(v*ceil_div(v-1,k-1),k)
def is_pp(q):
    if q<2: return False
    for p in range(2,q+1):
        if q%p==0:
            while q%p==0: q//=p
            return q==1
for v,k,val in cases:
    Lk=L(v,k); out=[]
    # Todorov Thm 2.1: n=s^2+a s+1, k=s+a, s>=a>1  <=> n=sk+1, k/2<=s<=k-2 ; gives C>=L+1 with L=s^2+s+1
    if (v-1)%k==0:
        s=(v-1)//k; a=k-s
        if s>=a>1: out.append(f"T2.1 applies: s={s},a={a}, L={s*s+s+1}, gives >= {s*s+s+2}")
        else: out.append(f"T2.1: n=sk+1 with s={s} but a={a} not in range (s>=a>1)")
    else: out.append("T2.1: n != sk+1 (n-1=%d not divisible by k=%d)"%(v-1,k))
    # Todorov Thm 3.1: n-1=s(k-1), s>3
    if (v-1)%(k-1)==0:
        s=(v-1)//(k-1)
        if s>3:
            if k>s:
                A=F(s*s+s)-F(2*s*(s-1),k); out.append(f"T3.1(A) applies: s={s}, k>s: C >= {s*s+s} - {2*s*(s-1)}/{k} = {float(A):.4f} -> >= {ceil(A)}")
            else: out.append(f"T3.1: s={s} but k<=s (case (B) only)")
        else: out.append(f"T3.1: s={s} <= 3")
    else: out.append("T3.1: (k-1) does not divide n-1")
    # Todorov Cor 3.2: q prime power >3, n-1=q(k-1), k=qr, k>2q(q-1)
    if (v-1)%(k-1)==0:
        q=(v-1)//(k-1)
        out.append(f"C3.2: q={q} prime power={is_pp(q)}, q|k={k%q==0}, k>2q(q-1)={k>2*q*(q-1)}")
    # Todorov Thm 4.4: n-1=q(k-1)-j, 0<=j<k-1, q>=5, j^2>=q-1, k>=(j+1)(q^2-q+1)  => C>=q^2+q
    ok=[]
    for q in range(5,200):
        j=q*(k-1)-(v-1)
        if 0<=j<k-1 and j*j>=q-1 and k>=(j+1)*(q*q-q+1): ok.append((q,j))
    cand=[(q,q*(k-1)-(v-1)) for q in range(5,200) if 0<=q*(k-1)-(v-1)<k-1]
    out.append(f"T4.4: q with 0<=j<k-1: {cand}; min k needed (j+1)(q^2-q+1)="+str([(j+1)*(q*q-q+1) for q,j in cand])+f" vs k={k}; applies={ok}")
    # BBHMS (lambda=1)
    t34=((v+1)%(k-1)==0) and ((v*(v+1))%(k*(k-1))==0) and v<=k*k-k-1
    t42=(v%(k-1)==0) and ((v*v+k-1)%(k*(k-1))==0) and v<=k*k-2*k+1
    out.append(f"BBHMS T3.4 conditions: (v+1)%(k-1)={(v+1)%(k-1)}, v(v+1)%k(k-1)={(v*(v+1))%(k*(k-1))}, v<=k^2-k-1:{v<=k*k-k-1} -> applies={t34}")
    out.append(f"BBHMS T4.2 conditions: v%(k-1)={v%(k-1)}, (v^2+k-1)%k(k-1)={(v*v+k-1)%(k*(k-1))}, v<=k^2-2k+1:{v<=k*k-2*k+1} -> applies={t42}")
    wk=((v-1)%(k-1)==0) and ((v*(v-1))%k==1)
    out.append(f"BBHMS intro ('well-known'): (v-1)%(k-1)==0 and v(v-1)%k==1 -> applies={wk}")
    best=Lk+(1 if (t34 or t42 or wk) else 0)
    print(f"C({v},{k},2): Schoenheim L={Lk}; our value {val} (we rule out b={val-1}); best bound from the two papers' theorems: >= {best}")
    for o in out: print("    ",o)
