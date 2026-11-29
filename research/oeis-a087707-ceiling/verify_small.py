import csv
from collections import Counter
from fractions import Fraction
from pathlib import Path
here=Path(__file__).resolve().parent
counts=Counter()
first={}
for n in range(1,100001):
    x=Fraction(n)
    m=0
    while m==0 or x.denominator>1:
        x=Fraction(5*(-(-x.numerator//x.denominator)),3)
        m+=1
    assert x>n
    counts[m]+=1
    first.setdefault(m,n)
with (here/'test.csv').open() as fh:
    supplied={int(row['steps']):(int(row['count']),int(row['least_start'])) for row in csv.DictReader(fh)}
assert supplied=={m:(count,first[m]) for m,count in counts.items()}
print('100000 direct rational orbits match every histogram count and least starter.')
