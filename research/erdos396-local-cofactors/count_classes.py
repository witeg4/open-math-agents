"""Count complete prime-power residue classes certifying an entire descending window."""
from collections import defaultdict
from fractions import Fraction
from math import prod
from check_blocks import central,factorial_value

def levels(k,p,t,surplus=0):
    # The key -1 denotes a low residue already exceeding k. Such a residue
    # can never meet a window row again as more high digits are appended.
    counts={(0,0,0):1}
    place=1
    yield 0
    for _ in range(t):
        after=defaultdict(int)
        modulus=p*place
        for (r,carry,balance),ways in counts.items():
            if r<0:
                low_digits=(p-carry+1)//2
                after[-1,0,balance]+=ways*low_digits
                after[-1,1,min(surplus,balance+1)]+=ways*(p-low_digits)
                continue
            for digit in range(p):
                child=r+digit*place
                nxt=int(2*digit+carry>=p)
                if child<=k:
                    demand=1+(k-child)//modulus
                    after[child,nxt,balance+nxt-demand]+=ways
                else:
                    after[-1,nxt,min(surplus,balance+nxt)]+=ways
        counts=after
        place=modulus
        assert sum(counts.values())==place
        yield sum(n for (r,c,b),n in counts.items() if r<0 and b>=surplus)

def count_classes(k,p,t,surplus=0):
    for result in levels(k,p,t,surplus):
        pass
    return result

def brute(k,p,t,d):
    return sum(central(r,p)>=d+factorial_value(r,p)-factorial_value(r-k-1,p)
               for r in range(k+1,p**t))

def run():
    for k in (0,1,2,5,11,16):
        for p in (2,3,5,7):
            for t in range(1,6):
                for d in (0,1,3):
                    assert count_classes(k,p,t,d)==brute(k,p,t,d)
    print('360 independent enumeration checks passed.')
    ps=(2,3,5,7,11,13)
    for t in (16,32,48,64,96):
        values=[Fraction(count_classes(16,p,t),p**t) for p in ps]
        total=prod(values)
        print('t',t,'certified fractions',*(f'{float(q):.9f}' for q in values),
              'joint',f'{float(total):.12f}','fail per billion, rounded up',
              ((1-total).numerator*10**9+(1-total).denominator-1)//(1-total).denominator)
if __name__=='__main__':
    run()
