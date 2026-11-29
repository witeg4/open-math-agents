import csv
from pathlib import Path
p=Path(__file__).resolve().parent
def table(name):
    with (p/name).open() as f:
        return {int(row['steps']):(int(row['count']),int(row['least_start'])) for row in csv.DictReader(f)}
a=table("depth29.csv")
b=table("meet29.csv")
assert b=={k:v for k,v in a.items() if k>29}
assert all(a[k][0]==2**(k-1)*3**(29-k) for k in range(1,30))
assert sum(v[0] for v in a.values())==3**29
print('Independent forward trie and two-block matching agree for every first-return count and least start at steps 30 through',max(a))
