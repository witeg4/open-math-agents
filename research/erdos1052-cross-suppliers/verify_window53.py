"""Check the two additional candidate pairs below 2^53."""
import gzip
import json
from pathlib import Path
from verify_cross_orders import prime, verify

def main():
    z = 2405286912458753
    assert pow(2, 1 << 29, z) == z-1
    records = Path(__file__).with_name('index29-orders.json.gz')
    verify({str(z): json.loads(gzip.decompress(records.read_bytes()))})

    q = 6597069766657
    assert prime(q) and q > 24989 and q % 3 == 1
    assert pow(2, 1 << 38, q) == q-1
    assert (q+1) % 7 == 0 and (223+1) % 7 == 0 and q != 223
    print('Excluded index 38 by two simple suppliers of 7.')

if __name__ == '__main__':
    main()
