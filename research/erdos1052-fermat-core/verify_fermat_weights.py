"""Independent top-down search for a core lighter than the reported forced multiplicity bound."""
from collections import Counter
from pathlib import Path
from math import prod
import json

def verify(row,result):
    roots=tuple(map(int,row['roots']))
    graph={int(p):Counter(int(x) for x in children if int(x)!=2) for p,children in row['children'].items()}
    vertices=sorted(graph,reverse=True)
    idx={n:i for i,n in enumerate(vertices)}
    edges=[[(idx[r],m) for r,m in graph[n].items()] for n in vertices]
    base=[int(n in roots) for n in vertices]
    limit=int(result['lower'])
    core=set(map(int,result['support']))
    d=base[:];weight=1
    for i,n in enumerate(vertices):
        if n in core:weight*=n**max(2,d[i])
        elif d[i]:
            assert d[i]==1
            for j,m in edges[i]:d[j]+=m
    assert weight==limit
    nodes=0
    def cheaper(i,d,weight):
        nonlocal nodes
        nodes+=1
        if weight>=limit:return False
        while i<len(vertices) and d[i]==0:i+=1
        if i==len(vertices):return True
        n=vertices[i];hits=d[i]
        # All parents are larger than n. No subsequent decision can change hits.
        if cheaper(i+1,d,weight*n**max(2,hits)):return True
        if hits!=1:return False
        copied=d[:]
        for j,m in edges[i]:copied[j]+=m
        return cheaper(i+1,copied,weight)
    assert not cheaper(0,base,1)
    return nodes

def main():
    root=Path(__file__).parent
    results=json.loads((root/'fermat-optimal-weights.json').read_text())
    total=0
    for result in results:
        t=result['index'];row=json.loads((root/'many-fermat-graphs'/f'F-{t}.json').read_text())
        total+=verify(row,result)
    print(len(results),'exact multiplicity minima verified;',total,'top-down states checked.')
if __name__=='__main__':main()
