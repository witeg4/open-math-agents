"""Exact rational abundance bounds for an even exponent of the smaller repeated prime."""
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
class OpenBranch(Exception):
    pass
def run(w,Z=2**46,limit=12000,lookahead=0,residue_bound=False,chain_depth=None,fanout=24,binary_floor=128):
    extra=0
    initial=(31,223,607)
    min_f=32
    assert 2 <= binary_floor <= 2**20
    base=F(2**binary_floor+1,2**binary_floor)*F(w**min_f+1,w**min_f)*F(Z*Z+1,Z*Z)
    @lru_cache(None)
    def possible(p):
        if p<2100 or p in (extra,w) or any((p+1)%q==0 for q in (3,5,7,19)):return False
        return all(pow(a,p-1,p)==1 for a in (2,3,5,7,11))
    @lru_cache(maxsize=120000)
    def weight(q,h):
        if not h:return ceiling(2*q-1)
        worst=ceiling(2*(fanout+1)*q-1)
        for mult in range(1,fanout+1):
            donor=2*mult*q-1
            if ceiling(donor)<=worst:break
            if possible(donor):
                worst=max(worst,F(donor+1,donor)*weight(donor,h-1))
        return min(worst,weight(q,h-1))
    @lru_cache(maxsize=120000)
    def cost(p):
        return F(p+1,p)*weight(p,chain_depth)
    # A terminal's successor is exactly 2^k w^i z^j. Sum 2/(p+1)
    # over the omitted infinite strips before taking the reciprocal.
    kmax=max(100,Z.bit_length()+12);imax=max(5,(Z.bit_length()+12)//(w.bit_length()-1));inv=sum((F(1,w**i) for i in range(imax+1)),F(0))
    tail=F(2*w,(w-1)*(Z-1))+2*(F(w,w-1)-inv)+F(2,2**kmax)*inv
    if residue_bound:
        tail-=F(4,3*Z)
    assert 0<tail<1
    terminals=sorted((1<<k)*w**i-1 for k in range(1,kmax+1) for i in range(imax+1)
                     if possible((1<<k)*w**i-1))
    @lru_cache(None)
    def terminal_cap(L):
        return prod(((ceiling(p) if chain_depth is None else cost(p)) for p in terminals if p>=L),start=1/(1-tail))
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
    @lru_cache(None)
    def capacity(L,tags):
        # If p+1 contains an unprocessed factor beyond the charged q, then
        # p+1 >= 2*q*L. A z factor forces p+1 >= 2*q*Z. Below both cutoffs
        # d(p) is represented by current tags and every such p is enumerated.
        if chain_depth is not None:
            cuts={q:min((1<<lookahead)*L,2*q*min(L,Z)-1) for q in tags}
            prices={q:ceiling(cut) for q,cut in cuts.items()}
            for n in range(lookahead):
                for p,d in candidates(L<<n,tags):
                    if d>1:
                        q=min(q for q in tags if d%q==0)
                        if p<cuts[q]:prices[q]=max(prices[q],cost(p))
            return prod((min(weight(q,chain_depth),prices[q]) for q in tags),start=F(1))
        floors={q:min((1<<lookahead)*L,2*q*min(L,Z)-1) for q in tags}
        for n in range(lookahead):
            for p,d in candidates(L<<n,tags):
                if d>1:
                    q=min(q for q in tags if d%q==0)
                    floors[q]=min(floors[q],p)
        return prod((ceiling(max(L,2*q-1,floors[q])) for q in tags),start=F(1))
    tally=Counter()
    def visit(L,tags,ratio):
        tally['visited']+=1
        if tally['visited']>limit:raise OpenBranch('visit limit')
        if ratio>=TARGET:
            tally['lower']+=1;return
        if lookahead:
            gap=TARGET/ratio-1
            minimum=1+gap.denominator//gap.numerator
            L=max(L,1<<(minimum.bit_length()-1))
        upper=ratio*base*terminal_cap(L)*capacity(L,tags)
        if upper<TARGET:
            tally['upper']+=1;return
        if (2*L>4*Z-1 if residue_bound else L>=Z):raise OpenBranch('cutoff')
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
    try:visit(2048,initial,F(1))
    except OpenBranch as e:tally[str(e)]+=1
    return tally
if __name__=='__main__':
    import sys
    for w in map(int,sys.argv[1:]):
        print(w,dict(run(w)),flush=True)
