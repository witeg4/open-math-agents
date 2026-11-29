"""Check the least cofactor and the exact count below p^m at odd primes."""
from check_blocks import central

def check(p,m):
    stop=p**m
    good=[u for u in range(1,stop) if central(u,p)>=m]
    predicted=(p-1)//2*((p+1)//2)**(m-1)
    assert len(good)==predicted
    assert good[0]==(stop+1)//2
    return len(good)

if __name__=='__main__':
    for p,limit in [(3,9),(5,7),(7,6),(11,5),(13,4)]:
        print(p,[check(p,m) for m in range(1,limit+1)])
