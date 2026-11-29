"""Compare the rational-return condition, the accelerated map and its inverse on finite starts."""
from collections import Counter
def strip(n,p,q):
    a=0
    while n and n%p==0:
        n//=p
        a+=1
    return n*q**a,a
def turn(y):
    z,a=strip(y,3,5)
    w,b=strip(z-1,3,5)
    return w+1,a,b
def previous(y):
    z,_=strip(y-1,5,3)
    return strip(z+1,5,3)[0]
def direct(n):
    j=1
    while n%3:
        n=(5*n+2)//3
        j+=1
    return j
def verify(n):
    y=2*n+2
    steps=1
    rounds=0
    while y%3==0:
        z,a,b=turn(y)
        assert z>y and a>0
        if y%5:assert previous(z)==y
        assert z%2==0
        steps+=a+b
        rounds+=1
        y=z
    assert y%3==2 and turn(y)[0]==y
    assert steps==direct(n)
    return steps,rounds
if __name__=='__main__':
    outcomes=Counter()
    count=0
    for n in range(2,3000001,3):
        j,r=verify(n)
        outcomes[j,r]+=1;count+=1
    print('positive starts:',count,'maximum first-return steps:',max(j for j,r in outcomes),'maximum two-run rounds:',max(r for j,r in outcomes))
    for n in (19684709423,61144259590120):
        if n%3==2:print(n,verify(n))
