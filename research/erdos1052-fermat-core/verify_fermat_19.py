"""Verify F_19 roots, descendant factorizations and minimum cuts by independent exhaustive masks."""
from collections import Counter
from itertools import combinations
from math import gcd,prod
from pathlib import Path
import json

def run(root):
    data=json.loads((root/'fermat-19-graph.json').read_text())
    expected=json.loads((root/'fermat-19-cuts.json').read_text())
    prime=set()
    for key,cert in sorted(data['primes'].items(),key=lambda row:int(row[0])):
        n,w,f=int(key),int(cert['w']),list(map(int,cert['factors']))
        if n>2:
            assert all(x in prime for x in f) and prod(f)==n-1
            assert pow(w,n-1,n)==1 and all(gcd(pow(w,(n-1)//x,n)-1,n)==1 for x in set(f))
        else:assert n==2
        prime.add(n)
    roots=tuple(map(int,data['roots']))
    assert len(set(roots))==3 and all(n in prime and pow(2,2**19,n)==n-1 for n in roots)
    graph={int(k):list(map(int,v)) for k,v in data['children'].items()}
    for n,children in graph.items():
        assert n in prime and prod(children)==n+1 and all(x in prime for x in children)
        assert all(x==2 or x in graph and x<n for x in children)
    vertices=sorted(graph,reverse=True)
    bit={n:1<<i for i,n in enumerate(vertices)}
    seed=sum(bit[n] for n in roots)
    edges=[]
    for n in vertices:
        multiplicity=Counter(r for r in graph[n] if r!=2)
        edges.append((bit[n],sum(bit[r] for r in multiplicity),
                      sum(bit[r] for r in multiplicity if multiplicity[r]>1)))
    def valid(core):
        seen=seed
        for parent,children,squares in edges:
            if seen & parent and not core & parent:
                if (squares | (seen & children)) & ~core:return False
                seen |= children
        return True
    answers=[]
    for row in expected:
        excluded=sum(bit[int(x)] for x in row['excluded'])
        solutions={frozenset(map(int,s)) for s in row['solutions']}
        answers.append((excluded,int(row['minimum']),solutions,set()))
    checked=0
    for size in range(1+max(item[1] for item in answers)):
        for selection in combinations(vertices,size):
            mask=sum(bit[n] for n in selection)
            checked+=1
            if not valid(mask):continue
            for excluded,minimum,_,found in answers:
                if not (mask&excluded) and size<=minimum:
                    assert size==minimum
                    found.add(frozenset(selection))
    for _,_,solutions,found in answers:assert solutions==found
    print(len(prime),'certified primes;',len(graph),'odd vertices;',checked,'candidate core masks;',len(answers),'minimum-cut comparisons.')

if __name__=='__main__':
    run(Path(__file__).resolve().parent)
