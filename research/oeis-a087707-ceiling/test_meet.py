"""Reconcile independent tail tables with the full positive-start distributions."""
import csv
from pathlib import Path
p=Path(__file__).resolve().parent
def table(name):
    with (p/name).open() as f:
        return {int(row['steps']):(int(row['count']),int(row['least_start'])) for row in csv.DictReader(f)}
for depth in (29,32):
    forward=table(f'depth{depth}.csv')
    blocks=table(f'meet{depth}.csv')
    assert blocks=={k:v for k,v in forward.items() if k>depth}
    assert all(forward[k][0]==2**(k-1)*3**(depth-k) for k in range(1,depth+1))
    assert sum(v[0] for v in forward.values())==3**depth
    print(f'Depth {depth}: independent first-return counts and least starts agree through {max(forward)} steps.')
