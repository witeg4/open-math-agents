"""Optimize distinct marked leaves within each finite simple-shift descendant tree."""
from collections import Counter
from functools import lru_cache
from math import isqrt
from array import array
import sys


def run(limit):
    least = array('I',range(limit+2))
    for p in range(2,isqrt(limit+1)+1):
        if least[p] == p:
            for v in range(p*p,limit+2,p):
                if least[v] == v:
                    least[v]=p

    @lru_cache(maxsize=200000)
    def row(t):
        value=t+1
        children=Counter()
        while value>1:
            q=least[value]
            value//=q
            if q>=7:
                children[q]+=1
        return children

    @lru_cache(maxsize=200000)
    def best(state):
        if not state:
            return 0
        q,k = state[-1]
        rest = state[:-1]
        # All remaining candidate suppliers are smaller than q, so none
        # can subsequently change the number of copies of q in these shifts.
        if k>=2:
            return best(rest)
        leave = 1 + best(rest)
        if not row(q):
            return leave
        next_state = Counter(dict(rest))
        next_state.update(row(q))
        return max(leave,best(tuple(sorted(next_state.items()))))

    first={}
    for t in range(3,limit+1,2):
        if least[t]==t:
            val=best(tuple(sorted(row(t).items())))
            first.setdefault(val,t)
    return first


if __name__=="__main__":
    print(run(int(sys.argv[1]) if len(sys.argv)>1 else 10**6))
