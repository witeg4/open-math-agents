"""Verify sharp prime-shift root thresholds without a factorization library."""
from pathlib import Path
from math import gcd,isqrt,prod
import json

def prime_small(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def products_upto(primes,count,upper):
    # Choose the largest mark first. Remaining marks lie below it.
    if not count:
        yield 1
        return
    minimum=prod(primes[:count-1])
    for i in range(count-1,len(primes)):
        q=primes[i]
        if q*minimum>upper:
            break
        for tail in products_upto(primes[:i],count-1,upper//q):
            yield q*tail

def main():
    data=json.loads(Path(__file__).with_name('large-thresholds.json').read_text())
    certified=set()
    for p,(witness,fs) in sorted((int(k),v) for k,v in data['primes'].items()):
        if p==2:
            assert (witness,fs)==(1,[])
        else:
            assert p>2 and prod(fs)==p-1 and set(fs)<=certified
            assert pow(witness,p-1,p)==1
            assert all(gcd(pow(witness,(p-1)//q,p)-1,p)==1 for q in set(fs))
        certified.add(p)
    assert [r['m'] for r in data['rows']]==list(range(1,21))
    for row in data['rows']:
        m,t,marks,skips=(row[k] for k in ('m','t','marks','earlier'))
        assert t in certified and 2*prod(marks)==t+1
        assert len(set(marks))==m and all(q>=7 and prime_small(q) for q in marks)
        # All m least candidate marks are at most the largest attaining mark.
        initial=[q for q in range(7,max(marks)+1) if prime_small(q)][:m]
        assert len(initial)==m
        smallest=prod(initial)
        assert 7*(t+1)<26*smallest and t+1<4*smallest
        upper=(t+1)//2
        last_limit=upper//prod(initial[:-1])
        eligible=[q for q in range(7,last_limit+1) if prime_small(q)]
        candidates=sorted(2*v-1 for v in products_upto(eligible,m,upper))
        assert candidates[-1]==t and len(candidates)==len(skips)+1
        for n,b in zip(candidates,skips):
            assert 1<b<n and (gcd(b,n)>1 or pow(b,n-1,n)!=1)
        print(m,t,len(skips))

if __name__=="__main__":
    main()
