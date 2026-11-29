"""Enumerate all individually reachable marked primes in the small-donor regime."""
from collections import Counter
from repeated_capacity import run

def reachable(initial,children,base):
    seeds=Counter(initial)
    targets=set()
    def descend(t,ancestors):
        used=ancestors.copy()
        used.update(children[t])
        for q,k in Counter(children[t]).items():
            if q<7 or k!=1 or used[q]!=1:continue
            targets.add(q)
            if q!=base and seeds[q]+used[q]==1:
                descend(q,used)
    for t,k in seeds.items():
        if t>=7 and t!=base and k==1:
            descend(t,Counter())
    return targets

if __name__=='__main__':
    by_base={};all_targets=set();virtual={}
    for b,e,v,fs,children,bound in run(10**10):
        targets=reachable(fs,children,b)
        assert bound<=len(targets)
        by_base[b]=max(bound,by_base.get(b,0))
        all_targets.update(targets)
        for q in targets:virtual.setdefault(q,(b,e))
    print('Distinct attainable terminal primes in the relaxation',len(all_targets),
          'largest',max(all_targets),'source',virtual[max(all_targets)])
    print('Sum over distinct donor bases',sum(by_base.values()))
