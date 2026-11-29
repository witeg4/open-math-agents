"""Check a list of excluded binary-exponent valuations with Proth witnesses."""
import json
from math import isqrt
from pathlib import Path

def main():
    witnesses = json.loads(Path(__file__).with_name('fermat-index-witnesses.json').read_text())
    ordinary_small = {3, 5, 7, 19, 31, 223, 607}
    suppliers = {3:5, 5:19, 7:223, 19:607}
    def small_prime(q):
        return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
    for t,k,n,a,reason,*details in witnesses:
        p = k*(1 << n)+1
        assert t >= 20 and n > 0 and 0 < k < 1 << n and k%2 == 1
        assert pow(a,(p-1)//2,p) == p-1 and pow(2,1 << t,p) == p-1
        if reason == 'small-residue-two':
            assert p%3 == 2 and 24989 < p < 2**50
            continue
        assert p > 24989 and p%3 == 1
        path, q = details
        for v in path:
            assert small_prime(v) and (p+1)%v == 0 and 2100 <= v < 2**50
            assert v > 24989 or v%4 != 1
            p = v
        assert small_prime(q) and (p+1)%q == 0
        if reason == 'forbidden':
            assert q < 2100 and q not in ordinary_small and q != 2
        else:
            assert reason == 'saturated' and q in suppliers
            assert p != suppliers[q] and (suppliers[q]+1)%q == 0
    indices=sorted({row[0] for row in witnesses})
    print('Excluded',len(indices),'binary-exponent valuations:',indices)
if __name__=='__main__':
    main()
