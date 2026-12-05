# quick local search for an 18-block (18,5,2) covering (C(18,5,2)=18 is classical), then double it to (36,10,2)
import random,itertools
random.seed(1)
v,k,b=18,5,18
P=list(itertools.combinations(range(v),2))
def unc(B):
    c=set()
    for x in B: c.update(itertools.combinations(sorted(x),2))
    return [p for p in P if p not in c]
for trial in range(200):
    B=[random.sample(range(v),k) for _ in range(b)]
    best=len(unc(B))
    for it in range(20000):
        i=random.randrange(b); j=random.randrange(k); old=B[i][j]; new=random.choice([p for p in range(v) if p not in B[i]])
        B[i][j]=new; u=len(unc(B))
        if u<=best: best=u
        else: B[i][j]=old
        if best==0: break
    if best==0: break
print('trial',trial,'uncovered',best)
D=[sorted([2*p+1 for p in x]+[2*p+2 for p in x]) for x in B]
assert not [p for p in itertools.combinations(range(1,37),2) if not any(p[0] in s and p[1] in s for s in map(set,D))]
open('witness18_doubled.txt','w').write("\n".join(" ".join(map(str,x)) for x in D)+"\n")
print('36,10 doubled design: 18 blocks, all pairs covered')
