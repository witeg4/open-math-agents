"""Bound the marked targets with a simple ancestor funded by 2^a+1."""
from collections import Counter
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import json


def read_data():
    data=json.loads(Path(__file__).with_name("binary-data.json").read_text())
    roots, children, certs = ({int(k):v for k,v in data[key].items()}
                              for key in ("roots","children","primes"))
    verified=set()
    for p,(w,fs) in sorted(certs.items()):
        if p==2:
            assert (w,fs)==(1,[])
        else:
            assert p>2 and prod(fs)==p-1 and set(fs)<=verified
            assert pow(w,p-1,p)==1
            assert all(gcd(pow(w,(p-1)//q,p)-1,p)==1 for q in set(fs))
        verified.add(p)
    assert sorted(roots)==list(range(1,max(roots)+1))
    for a,fs in roots.items():
        assert prod(fs)==2**a+1 and set(fs)<=verified
    for t,fs in children.items():
        assert t in verified and prod(fs)==t+1 and set(fs)<=verified
    for fs in [*roots.values(),*children.values()]:
        assert all(q in children for q,e in Counter(fs).items() if q>=7 and e==1)
    return roots,children


def capacity(initial, children, repeated_base=None):
    @lru_cache(maxsize=None)
    def best(state):
        if not state:
            return 0
        q,from_binary,from_simple=state[-1]
        others=state[:-1]
        leave=best(others)+int(from_simple==1)
        if q==repeated_base or from_binary+from_simple!=1:
            return leave
        additions=Counter(p for p in children[q] if p>=7)
        if not additions:
            return leave
        pending={p:(b,s) for p,b,s in others}
        for p,m in additions.items():
            b,s=pending.get(p,(0,0))
            pending[p]=(b,min(2,s+m))
        expand=best(tuple(sorted((p,b,s) for p,(b,s) in pending.items())))
        return max(leave,expand)
    return best(tuple(sorted((q,min(2,k),0) for q,k in Counter(initial).items() if q>=7)))


if __name__=="__main__":
    roots,children=read_data()
    results={a:capacity(fs,children) for a,fs in roots.items()}
    print("Exponents checked:",len(results))
    for bound in sorted(set(results.values())):
        print(bound,[a for a in sorted(results) if results[a]==bound])
