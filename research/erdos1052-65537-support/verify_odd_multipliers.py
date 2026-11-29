"""Check that all odd third-prime exponents have no prime factor below 37."""
from pathlib import Path
from math import isqrt
import json

def prime(q):
    return q >= 2 and all(q % k for k in range(2, isqrt(q) + 1))

def main():
    rows = json.loads(Path(__file__).with_name('odd-multipliers.json').read_text())
    expected = {(y,l) for y in (7933,8191,16381,19423) for l in range(3,37) if prime(l)}
    checked = set()
    for y, l, (reason, witness) in rows:
        assert (y,l) in expected and (y,l) not in checked
        checked.add((y,l))
        if reason == 'divisor':
            assert witness > 2 and witness % 2 and witness % 3 == 2
            assert pow(y,l,witness) == witness-1
            continue
        path = witness
        assert all(prime(q) for q in path) and pow(y,l,path[0]) == path[0]-1
        for parent, child in zip(path,path[1:]):
            assert parent >= 2100 and parent not in (y,65537,14379237889,70657,341114881,170557441)
            assert (parent+1) % child == 0
        if reason == 'occupied':
            assert path[-1] in (3,5,7,19)
        else:
            assert reason == 'forbidden' and path[-1] < 2100 and path[-1] not in (2,3,5,7,19,31,223,607)
    assert checked == expected
    print('40 certificates verified. Every odd third-prime exponent is at least 37.')

if __name__ == '__main__':
    main()
