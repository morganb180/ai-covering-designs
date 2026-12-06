#!/usr/bin/env python3
"""Randomized brute-force test of the knapsack accounting lemma (Lemma 3 in the preprint).
Builds random abstract configurations: L low points (degree r0, extra 0), H non-low points with extra t_z>=1, sum t_z=E;
x = a low point; r0 'slots lists' of size k-1 filled so that every other point appears >=1 times and total slots
= v-1+s0. Checks L-1 <= q <= L-1+s0 and E+D <= sum_i e_i <= E+D(E-H+1) where q = #low slots, D = L-1+s0-q,
e_i = sum of extras of non-low points in block i (with multiplicity). H=0 forces E=0 and D=0."""
import random
random.seed(1)
bad=0; n=0
for trial in range(200000):
    H=random.randint(0,6); E=random.randint(H,H+8) if H else 0
    L=random.randint(1,8); s0=random.randint(0,4); r0=random.randint(1,5)
    v=L+H; slots=v-1+s0
    if slots<=0 or slots%r0: continue
    # extras
    t=[1]*H
    for _ in range(E-H): t[random.randrange(H)]+=1
    others=[('L',i) for i in range(L-1)]+[('N',j) for j in range(H)]
    fill=others+[random.choice(others) for _ in range(s0)] if others else []
    if len(fill)!=slots: continue
    random.shuffle(fill); kk=slots//r0
    blocks=[fill[i*kk:(i+1)*kk] for i in range(r0)]
    q=sum(1 for b in blocks for p in b if p[0]=='L'); D=L-1+s0-q
    se=sum(t[p[1]] for b in blocks for p in b if p[0]=='N')
    ok = (L-1<=q<=L-1+s0) and ((H==0 and D==0 and se==0) or (H>0 and E+D<=se<=E+D*(E-H+1)))
    n+=1; bad+= not ok
print(f"tested {n} configurations, violations {bad}")
