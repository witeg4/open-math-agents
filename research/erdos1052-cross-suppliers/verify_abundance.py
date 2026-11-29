"""Exact rational exhaustion of the two odd bases in the cross-divisibility case."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from collections import Counter
from itertools import combinations
from sys import argv

Z=2**42
K=(3,5,7,19,31,223,607)
TARGET=2/prod((F(p+1,p) for p in K),start=F(1))
assert TARGET==F(4196191,4194304)
def ceiling(x):return F(x+1,x-1)
def run(w):
    extra={7933:3967,16381:8191}[w]
    initial={7933:(223,607),16381:(31,223,607)}[w]
    # The small direct seeds for 16381 exclude the odd exponents 3,5,7,9.
    min_f=3 if w==7933 else 11
    for j,q in [(3,37),(5,11),(7,71)]:
        assert pow(16381,j,q)==q-1 and q not in K and all(q%d for d in range(2,int(q**.5)+1))
    base=F(2**128+1,2**128)*F(w**min_f+1,w**min_f)*F(Z*Z+1,Z*Z)
    @lru_cache(None)
    def possible(p):
        if p<2100 or p in (extra,w) or any((p+1)%q==0 for q in (3,5,7,19)):return False
        return all(pow(a,p-1,p)==1 for a in (2,3,5,7,11))
    # A terminal's successor is exactly 2^k w^i z^j. Sum 2/(p+1)
    # over the omitted infinite strips before taking the reciprocal.
    kmax=100;imax=5;inv=sum((F(1,w**i) for i in range(imax+1)),F(0))
    tail=F(2*w,(w-1)*(Z-1))+2*(F(w,w-1)-inv)+F(2,2**kmax)*inv
    assert 0<tail<1
    terminals=sorted((1<<k)*w**i-1 for k in range(1,kmax+1) for i in range(imax+1)
                     if possible((1<<k)*w**i-1))
    @lru_cache(None)
    def terminal_cap(L):
        return prod((ceiling(p) for p in terminals if p>=L),start=1/(1-tail))
    @lru_cache(None)
    def candidates(L,tags):
        ds={1}
        for q in tags:ds|={q*d for d in ds if q*d<L}
        pairs=[]
        for d in ds:
            v=d
            while v<L:
                k=(L//v).bit_length()
                p=(v<<k)-1
                if L<=p<2*L and possible(p):pairs.append((p,d))
                v*=w
        assert len(set(p for p,d in pairs))==len(pairs)
        return sorted(pairs)
    tally=Counter()
    def visit(L,tags,ratio):
        tally['visited']+=1
        if ratio>=TARGET:
            tally['lower']+=1;return
        upper=ratio*base*terminal_cap(L)
        for q in tags:upper*=ceiling(max(L,2*q-1))
        if upper<TARGET:
            tally['upper']+=1;return
        assert L<Z, (w,L,tags,ratio,float(upper/TARGET))
        pool=prod(tags);pairs=candidates(L,tags)
        for count in range(len(pairs)+1):
            for chosen in combinations(pairs,count):
                consumed=prod(d for p,d in chosen)
                if pool%consumed:continue
                left=pool//consumed;new=[p for p,d in chosen]
                for q in tags:
                    if left%q==0:new.append(q);left//=q
                assert left==1
                exact=ratio*prod((F(p+1,p) for p,d in chosen),start=F(1))
                visit(2*L,tuple(sorted(new)),exact)
    visit(2048,initial,F(extra+1,extra))
    return tally
if __name__=='__main__':
    for w in (7933,16381):
        print(w,dict(run(w)),flush=True)
