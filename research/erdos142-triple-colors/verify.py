"""Exhaustively check the explicit cyclic templates and small interval examples."""
from pathlib import Path
import json

data = Path(__file__).resolve().parent
patterns = json.loads((data / "patterns.json").read_text())
templates = json.loads((data / "templates.json").read_text())

def interval_triples(a):
    return [(x, y-x) for x in a for y in a if x<y and 2*y-x in a]

def check_periodic():
    checks = 0
    for row in patterns:
        m, q, c = row['period'], row['palette'], row['pattern']
        assert len(c)==m and all(0<=v<q for v in c)
        for x in range(m):
            for t in range(1,m):
                assert len({c[x],c[(x+t)%m],c[(x+2*t)%m]})>=2
                checks += 1
    return checks

def check_templates():
    checks = 0
    for row in templates:
        m, d, sites = row['period'], row['size'], set(row['sites'])
        assert len(sites)==d and all(0<=x<m for x in sites)
        for x in sites:
            for t in range(1,m):
                assert (x+t)%m not in sites or (x+2*t)%m not in sites
                checks += 1
    return checks

def check_shifts():
    tests = 0
    for n in range(1,11):
        for bits in range(1,1<<n):
            a = {x+1 for x in range(n) if bits & (1<<x)}
            k, triples = len(a), interval_triples(a)
            for row in templates[:5]:
                m, d, sites = row['period'],row['size'],set(row['sites'])
                t = sum(step%m==0 for _,step in triples)
                den = n*d*d
                K = (m*m*(k+t)+den-1)//den
                sizes, errors = [], []
                for s in range(m):
                    b = {x for x in a if (s+x)%m in sites}
                    # Recompute progressions directly inside the subset.
                    sizes.append(len(b))
                    errors.append(len(interval_triples(b)))
                assert sum(sizes)==k*d and sum(errors)==t*d
                assert any(b and k**3*(b+e)<=K*n*b**3 for b,e in zip(sizes,errors))
                tests += 1
    return tests

if __name__ == '__main__':
    print('Cyclic coloring tests:',check_periodic())
    print('Cyclic template tests:',check_templates())
    print('Interval and template combinations:',check_shifts())
