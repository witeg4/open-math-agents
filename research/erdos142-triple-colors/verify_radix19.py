"""Exact local checks for the sharp K=2 bound on mixed radix-19 boxes."""
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json

root=Path(__file__).resolve().parent

def free(d,r):
    s=set(d)
    return all(any(a+i*(b-a) not in s for i in range(2,r)) for a in d for b in d if a<b)

def signed(d):
    return sum(2*b-a in d for a in d for b in d)

def subsets(d):
    for n in range(len(d)+1):
        yield from combinations(d,n)

def main():
    cert=json.loads((root/'radix19-pairs.json').read_text())
    letters=[d for d in subsets(tuple(range(10))) if d and free(d,4)]
    assert len(letters)==cert['valid_digit_sets']==667
    bad=[]
    for d in letters:
        if not any(19*len(b)**2>=len(d)**3 and free(b,3) for b in subsets(d)):
            bad.append(d)
    assert len(bad)==3 and set(bad)=={tuple(x['digits']) for x in cert['exceptions']}
    seen=set()
    for row in cert['pairs']:
        a,b=tuple(row['first']),tuple(row['second'])
        key=(a,b)
        assert key not in seen
        seen.add(key)
        s=set(row['sites'])
        assert s<={x+19*y for x in a for y in b}
        assert free(s,3) and 19**2*len(s)**2>=(len(a)*len(b))**3
    assert seen==set(combinations_with_replacement(bad,2))
    top=[d for d in letters if len(d)>=2]
    top_cost=max(Fraction(len(d)+signed(d),2*(d[-1]-d[0])) for d in top)
    paired_cost=max(Fraction(len(d)*len(f)+signed(d)*signed(f),2*19*(d[-1]-d[0])) for d in top for f in bad)
    assert top_cost==2 and paired_cost==Fraction(36,19)
    print(len(letters),'digit sets;',len(bad),'exceptional;',len(seen),'pair certificates')
    print('Maximum normalized costs of full leading blocks:',top_cost,paired_cost)
if __name__=='__main__':
    main()
