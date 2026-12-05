# local search for a b-block (v,k,2) covering, then multiply each point by m copies -> (m*v, m*k, 2) covering with b blocks
import random,itertools,sys
v,k,b,m,out,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],int(sys.argv[6]) if len(sys.argv)>6 else 1
random.seed(seed)
cnt=[[0]*v for _ in range(v)]
B=[random.sample(range(v),k) for _ in range(b)]
def add(bl,s):
    for x,y in itertools.combinations(bl,2): cnt[x][y]+=s; cnt[y][x]+=s
for bl in B: add(bl,1)
def unc(): return sum(1 for x in range(v) for y in range(x+1,v) if cnt[x][y]==0)
u=unc(); it=0
while u>0 and it<3000000:
    it+=1; i=random.randrange(b); j=random.randrange(k); old=B[i][j]
    new=random.randrange(v)
    if new in B[i]: continue
    # delta
    d=0
    for y in B[i]:
        if y==old: continue
        if cnt[old][y]==1: d+=1
        if cnt[new][y]==0: d-=1
    if d<=0 or random.random()<0.002:
        for y in B[i]:
            if y!=old: cnt[old][y]-=1; cnt[y][old]-=1; cnt[new][y]+=1; cnt[y][new]+=1
        B[i][j]=new; u+=d
print('uncovered',u,'iters',it)
if u==0:
    D=[sorted(m*p+c+1 for p in bl for c in range(m)) for bl in B]
    V=m*v
    assert all(any(x in s and y in s for s in map(set,D)) for x,y in itertools.combinations(range(1,V+1),2))
    open(out,'w').write("\n".join(" ".join(map(str,x)) for x in D)+"\n"); print('wrote',out,len(D),'blocks on',V,'points, all pairs covered')
