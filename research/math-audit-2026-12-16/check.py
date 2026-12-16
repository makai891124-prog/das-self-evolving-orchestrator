from itertools import product
from collections import Counter
def mul(a,b):
    # GF(4) with w*w = 1+w
    return (a if b&1 else 0) ^ ((a<<1 ^ (7 if a&2 else 0)) if b&2 else 0)
F=range(4)
K=list(product(F,repeat=2))
def loss(s,p):
    a,b=p
    return int(a!=b and (a[0]^mul(s,a[1]))==(b[0]^mul(s,b[1])))
Q=list(product(K,repeat=2))
hist=Counter(sum(loss(s,q) for s in F) for q in Q)
assert hist=={0:64,1:192}
print("collision count by pair",hist)
for s in F:
    assert max(loss(s,q) for q in Q)==1
    assert sum(loss(s,((0,0),(t,1))) for t in F)==1
# Given a deterministic partition of the uniform seed set, best conditional loss.
for colors in product(F,repeat=4):
    labels=set(colors)
    correct=sum(max(sum(loss(s,q) for s in F if colors[s]==c) for q in Q) for c in labels)
    assert correct==len(labels)
print("all 256 observations checked")
# Walsh support equality for the indicator of a coordinate subspace
for n in range(1,8):
    for d in range(n+1):
        w=[sum((-1)**((i&j).bit_count()) for i in range(2**d)) for j in range(2**n)]
        assert sum(x*x for x in w)==2**(d+n)
        assert sum(x!=0 for x in w)*2**d==2**n
print("35 Walsh subspace cases")
