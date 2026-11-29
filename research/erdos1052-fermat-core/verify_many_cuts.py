"""Verify Lucas arithmetic and exhaust all possible small fixed-core supports."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd,prod
from pathlib import Path
import json

def check(row):
    t=row['index']
    certified=set()
    for key,certificate in sorted(row['primes'].items(),key=lambda item:int(item[0])):
        n=int(key);w=certificate['w'];f=tuple(map(int,certificate['factors']))
        if n==2:assert not f
        else:
            assert n>2 and prod(f)==n-1 and set(f)<=certified
            assert pow(w,n-1,n)==1
            assert all(gcd(pow(w,(n-1)//d,n)-1,n)==1 for d in set(f))
        certified.add(n)
    roots=tuple(map(int,row['roots']))
    assert len(set(roots))==len(roots) and all(r in certified and pow(2,1<<t,r)==r-1 for r in roots)
    graph={int(k):tuple(map(int,v)) for k,v in row['children'].items()}
    vertices=sorted(graph,reverse=True)
    bit={r:1<<i for i,r in enumerate(vertices)}
    seed=sum(bit[r] for r in roots)
    edges=[]
    reachable=set(roots)
    for r in vertices:
        children=graph[r]
        assert r in certified and r in reachable and prod(children)==r+1 and set(children)<=certified
        mult=Counter(x for x in children if x>2)
        assert all(x<r and x in graph for x in mult)
        reachable.update(mult)
        edges.append((bit[r],sum(bit[x] for x in mult),sum(bit[x] for x in mult if mult[x]>1)))
    def permits(mask):
        seen=seed
        for r,children,twice in edges:
            if r&seen and not r&mask:
                if (twice|(seen&children))&~mask:return False
                seen|=children
        return True
    expected={frozenset(map(int,sol)) for sol in row['minimum_supports']}
    found=set();checked=0
    for size in range(row['minimum']+1):
        for s in combinations(vertices,size):
            checked+=1
            if permits(sum(bit[r] for r in s)):
                assert size==row['minimum']
                found.add(frozenset(s))
    assert expected==found and found
    return checked

def main():
    directory=Path(__file__).resolve().parent/'many-fermat-graphs'
    rows=sorted((json.loads(p.read_text()) for p in directory.glob('F-*.json')),key=lambda r:r['index'])
    assert len({r['index'] for r in rows})==len(rows)
    tested=sum(check(r) for r in rows)
    print(len(rows),'indices;',sum(len(r['roots']) for r in rows),'Fermat roots;',tested,'exhaustive masks')
    print('Minimum support histogram:',sorted(Counter(r['minimum'] for r in rows).items()))
    for k in range(5):
        density=sum((Fraction(1,1<<(1+r['index'])) for r in rows if r['minimum']>k),Fraction())
        print('At most',k,'distinct odd core primes:',density,'=',100*float(density),'percent of binary exponents excluded')
if __name__=='__main__':main()
