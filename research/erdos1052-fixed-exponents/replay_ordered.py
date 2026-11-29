"""Exhaustively test a fixed binary exponent, ordering the odd components by size."""
from argparse import ArgumentParser
from bisect import bisect_left,bisect_right
from collections import Counter
from functools import cache
from math import isqrt,prod

def primes_through(bound):
    flags=bytearray([1])*(bound+1)
    flags[:2]=bytes(2)
    for d in range(2,isqrt(bound)+1):
        if flags[d]:
            flags[d*d::d]=bytes((bound-d*d)//d+1)
    return [p for p in range(2,bound+1) if flags[p]]

def replay(a,table_bound,node_limit):
    primes=primes_through(table_bound)
    trial=[p for p in primes if p<=6999]
    assert table_bound>=7000
    @cache
    def supply(number):
        terms=[]
        for p in trial:
            if p*p>number:break
            exponent=0
            while number%p==0:
                number//=p
                exponent+=1
            if p!=2 and exponent:
                terms.append((p,exponent))
        if 2<number<7000**2:
            terms.append((number,1))
        return tuple(terms)
    rows=[]
    for p in primes[1:]:
        x,e=p,1
        while x<=table_bound:
            rows.append((x,p,e))
            x,e=x*p,e+1
    rows.sort()
    sizes=[row[0] for row in rows]
    stats=Counter()
    solutions=[]
    def descend(fixed,incoming,last,L,A,B):
        stats['states']+=1
        if stats['states']>node_limit:raise RuntimeError('incomplete: node limit')
        assert A>0 and B>0
        if any(incoming[p]>e for p,e in fixed.items()):
            stats['excess incoming']+=1
            return
        must={p:v for p,v in incoming.items() if p not in fixed}
        free=L-len(must)
        if free<0 or A<B:
            stats['infeasible']+=1
            return
        if A==B:
            if L==0 and not must:
                n=2**a*prod(p**e for p,e in fixed.items())
                assert (2**a+1)*prod(1+p**e for p,e in fixed.items())==2*n
                solutions.append(n)
                stats['solutions']+=1
                return
            stats['equality with unfinished rows']+=1
            return
        if not L:
            stats['infeasible']+=1
            return
        def enough(minimum):
            top=(minimum+1)**free
            bottom=minimum**free
            for p,e in must.items():
                power=p**e
                while power<minimum:power*=p
                top*=power+1
                bottom*=power
            return top*B>=bottom*A
        gap=A-B
        low=max(last+1,(B+gap-1)//gap,3)
        if not enough(low):
            stats['insufficient remaining product']+=1
            return
        too_large=low+1
        while enough(too_large):
            too_large*=2
        possible=low
        while too_large-possible>1:
            center=(too_large+possible)//2
            if enough(center):possible=center
            else:too_large=center
        if free:
            if possible>table_bound:
                raise RuntimeError(('incomplete: prime table',low,possible,fixed))
            candidates=rows[bisect_left(sizes,low):bisect_right(sizes,possible)]
        else:
            candidates=[]
            for p,e in must.items():
                x=p**e
                while x<=possible:
                    if x>=low:candidates.append((x,p,e))
                    x,e=x*p,e+1
        stats['enumerated intervals']+=1
        for x,p,e in candidates:
            if p in fixed or e<must.get(p,1):continue
            even_part=x+1
            cost=0
            while even_part%2==0:
                cost+=1
                even_part//=2
            if L-cost<len(must)-(p in must):continue
            supplied=incoming.copy()
            supplied.update(dict(supply(x+1)))
            if any(supplied[q]>f for q,f in fixed.items()) or supplied[p]>e:
                stats['inconsistent next components']+=1
                continue
            # The residual A/B is divided by (x+1)/x. Common factors are
            # immaterial for the exact integer tests above.
            descend(fixed|{p:e},supplied,x,L-cost,A*x,B*(x+1))
    descend({},Counter(dict(supply(2**a+1))),1,a+1,2**(a+1),2**a+1)
    print('exhausted a=',a,'solutions=',sorted(solutions),dict(stats),flush=True)
    return sorted(solutions)
if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('exponent',type=int)
    parser.add_argument('--prime-table',type=int,default=2000000)
    parser.add_argument('--node-limit',type=int,default=1000000)
    args=parser.parse_args()
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    replay(args.exponent,args.prime_table,args.node_limit)
