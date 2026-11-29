"""Small independent checks of the odd-exponent valuation and prime layer formulas."""
from math import isqrt,prod
def factors(n):
    out={}
    d=2
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1
            n//=d
        d+=1 if d==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    return out
def v3(x):
    n=0
    while x%3==0:
        x//=3;n+=1
    return n
for n in [6,90]:
    f=factors(n)
    assert prod(p**j+1 for p,j in f.items())==2*n and f[2]%2
    budget=1+v3(f[2])+sum(v3(p+1)+v3(j) for p,j in f.items() if p!=2 and p%3==2 and j%2)
    assert budget==f[3]
    print('unitary-perfect',n,'v3',budget)
for ell,k,q in [(5,1,11),(5,2,251),(11,1,683),(17,1,43691)]:
    e=ell**k
    assert factors(q)=={q:1} and q%3==2
    assert pow(2,e,q)==q-1 and pow(-2,e,q)==1 and pow(-2,e//ell,q)!=1
    print('layer',ell,k,'forces prime',q,'of order',e)
