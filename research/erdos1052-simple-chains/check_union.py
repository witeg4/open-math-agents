"""Independently check the union by testing all descending simple-prime paths."""
from collections import Counter
from hashlib import sha256
from repeated_capacity import run
from small_donor_union import reachable

def direct(initial,children,base):
    seeds=Counter(initial)
    hits=set()
    def walk(path):
        t=path[-1]
        row=Counter(children[t])
        for q,k in row.items():
            if q<7 or k!=1:continue
            from_simple=Counter(x for p in path for x in children[p])
            if all(p!=base and seeds[p]+from_simple[p]==1 for p in path):
                if from_simple[q]==1:hits.add(q)
                if q!=base and seeds[q]+from_simple[q]==1:walk(path+(q,))
    for t,k in seeds.items():
        if t>=7 and k==1 and t!=base:walk((t,))
    return hits

if __name__=="__main__":
    reached=set();cases=0
    for b,e,v,fs,children,bound in run(10**10):
        actual=direct(fs,children,b)
        assert actual==reachable(fs,children,b)
        reached.update(actual);cases+=1
    print(cases,len(reached),max(reached),sha256((" ".join(map(str,sorted(reached)))+"\n").encode()).hexdigest())
