import sys
from local_ip import local_feasible, params
v,k,b=map(int,sys.argv[1:4]); r0,s0,E,St=params(v,k,b)
print('r0',r0,'s0',s0,'E',E,'Stot',St)
for l in range(k):
    h=k-1-l
    fe=[e for e in range(h if h else 0, (E if h else 0)+1) if local_feasible(v,k,b,l,e)]
    print(l, fe)
