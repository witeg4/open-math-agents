"""Convert bounded modular hits into Lucas-certified prime paths."""
import json,sys
from collections import Counter,defaultdict
from pathlib import Path
from math import prod
from small_dyadic import factors,certify,proof
from seed_sieve import obstruction

heights=defaultdict(set)
for file in sys.argv[2:]:
 for ln in Path(file).read_text().splitlines():
    items=ln.split()
    if items[0]!='hit':continue
    k,v=map(int,items[1:])
    for p in factors(v):
        certify(p)
        assert pow(3,1<<k,p)==p-1
        heights[k].add(p)
def shifts(r):
    fs=factors(r+1)
    for q in fs:certify(q)
    assert prod(fs)==r+1
    return [(q,v) for q,v in Counter(fs).items() if q>=5]
out={}
for k,roots in heights.items():
    f=obstruction(1<<k,sorted(roots),[],shifts)
    out[k]=dict(roots=sorted(roots),proof=f)
    print(k,out[k],flush=True)
Path(sys.argv[1]).write_text(json.dumps(dict(heights=out,primes=proof),separators=(',',':'))+'\n')
