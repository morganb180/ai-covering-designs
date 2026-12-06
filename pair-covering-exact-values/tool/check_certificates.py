#!/usr/bin/env python3
"""Independent exact re-check (pure Python integers, no solver, no scipy) of the integer Lagrangian certificates
used by the Lean formalization (lean/CoveringC73/certs/certs.json and certs_extra.json: 14 cases, 162 pooled certificates; the seven per-point certificates in certs4.json are checked in Lean only).
For a certificate [A, m1, m2, la, lc, beta] of case (v,k,b) with r0, E, h=k-A it checks
  (1) box inequality:  m1*a*(a+c) + m2*(a+c)^2 - la*a - lc*c >= beta  for all integers 0<=a<=A, 0<=c<=h;
  (2) it refutes the local profile (A,e) when (b-1)*beta > m1*A*(k*r0-v) + m2*k*(k*r0-v+e) - la*(r0-1)*A - lc*((r0-1)*h+e).
It then checks coverage: every profile (A,e), h<=e<=E, is either in the allowed table 'al' or refuted by a certificate.
Finally it reports for each case whether the pure-count condition  r0*(A_max-1) < v-E-1  holds.
This is the same arithmetic that Lean's `decide +kernel` checks; the LP solver that found the multipliers is not trusted.
Usage: python3 check_certificates.py [--appendix]   (--appendix prints the LaTeX rows used in the paper's appendix)"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
C = os.path.join(HERE, "..", "lean", "CoveringC73", "certs")
def refutes(v,k,b,r0,A,e,m1,m2,la,lc,beta):
    h=k-A
    return (b-1)*beta > m1*A*(k*r0-v)+m2*k*(k*r0-v+e)-la*(r0-1)*A-lc*((r0-1)*h+e)
def box_ok(k,A,m1,m2,la,lc,beta):
    h=k-A
    return all(m1*a*(a+c)+m2*(a+c)**2-la*a-lc*c>=beta for a in range(A+1) for c in range(h+1))
def runs(es):
    out=[];s=p=None
    for e in es:
        if s is None: s=p=e
        elif e==p+1: p=e
        else: out.append((s,p)); s=p=e
    if s is not None: out.append((s,p))
    return out
def main():
    cases=json.load(open(os.path.join(C,"certs.json")))
    cases.update(json.load(open(os.path.join(C,"certs_extra.json"))))
    appendix="--appendix" in sys.argv
    pure=[]; total=0
    for key,d in sorted(cases.items(), key=lambda kv: tuple(map(int,kv[0].split(",")))):
        v,k,b=d["v"],d["k"],d["b"]; r0=-(-(v-1)//(k-1)); E=b*k-v*r0
        assert (d["r0"],d["E"])==(r0,E)
        al={A:(lo,hi) for A,lo,hi in d["al"]}
        for c in d["certs"]:
            A,m1,m2,la,lc,beta=c
            assert box_ok(k,A,m1,m2,la,lc,beta), ("box",key,c)
        for A in range(1,k+1):
            for e in range(k-A,E+1):
                inal = A in al and al[A][0]<=e<=al[A][1]
                ok = inal or any(c[0]==A and refutes(v,k,b,r0,A,e,*c[1:]) for c in d["certs"])
                assert ok, ("uncovered",key,A,e)
        Amax=max(al); total+=len(d["certs"])
        pc = r0*(Amax-1) < v-E-1
        print(f"C({v},{k},2): b={b} r0={r0} E={E} certificates={len(d['certs'])} allowed A<= {Amax}: all profiles covered; pure count r0(Amax-1)={r0*(Amax-1)} < v-E-1={v-E-1}: {pc}")
        if pc:
            pure.append((v,k,b,r0,E,Amax,d))
    print(f"ALL CERTIFICATES VERIFIED ({total} certificates in {len(cases)} cases)")
    if appendix:
        for v,k,b,r0,E,Amax,d in pure:
            rows=[]
            for c in d["certs"]:
                A=c[0]
                if A<=Amax: continue
                es=[e for e in range(k-A,E+1) if refutes(v,k,b,r0,A,e,*c[1:])]
                rows.append((A,runs(es),c))
            print("%% case",v,k,b)
            for A,rr,c in rows:
                er=", ".join(f"{s}" if s==p else f"{s}--{p}" for s,p in rr)
                print(f"$({v},{k})$ & {A} & {er} & {c[1]} & {c[2]} & {c[3]} & {c[4]} & {c[5]} \\\\")
if __name__=="__main__": main()
