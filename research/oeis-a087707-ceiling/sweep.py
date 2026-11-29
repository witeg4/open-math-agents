"""Checkpoint first-return tails for intervals [1,3^D] and an optional residue mod 9."""
import csv
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path
root=Path(__file__).resolve().parent
def read(file):
    with file.open() as inp:
        return {int(r['steps']):(int(r['count']),int(r['least_start'])) for r in csv.DictReader(inp)}
def run(a,b,r9):
    d=a+b
    area=root/'segments-out'/f'{a}-{b}-r{r9}'
    area.mkdir(exist_ok=True,parents=True)
    count=Counter()
    least={}
    # Keep the units similar in cost when the block length changes.
    size=max(64,(1<<25)//(1<<b))
    total=1<<a
    completed=0
    for start in range(0,total,size):
        stop=min(start+size,total)
        path=area/f'{start:07}-{stop:07}.csv'
        if not path.exists():
            tmp=path.with_suffix('.partial')
            with tmp.open('w') as out:
                subprocess.run([str(root/'segments'),str(a),str(b),str(start),str(stop),str(r9)],stdout=out,check=True)
            tmp.replace(path)
        for j,(n,lo) in read(path).items():
            assert j>d and lo>0 and lo<=3**d and (r9==9 or lo%9==r9)
            count[j]+=n;least[j]=min(least.get(j,lo),lo)
        completed+=1
        if completed%32==0 or stop==total:
            print(f'depth={d} mod9={r9} rows={stop}/{total} verified_tails={sum(count.values())}',flush=True)
    expected=2**d if r9==9 else 2**(d-2)
    assert sum(count.values())==expected
    # Check each reported least witness directly against the integer recurrence.
    for j,lo in least.items():
        v=lo
        for _ in range(j-1):
            assert v%3
            v=(5*v+2)//3
        assert v%3==0
    h=max(count)
    dest=area/'result.json'
    report=dict(bound=3**d,depth=d,mod9=r9,tail_count=expected,max_steps=h,least_maximizer=least[h],maximizer_count=count[h],histogram={j:[count[j],least[j]] for j in sorted(count)})
    tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(report,indent=2)+'\n');tmp.replace(dest)
    print('COMPLETE', {k:v for k,v in report.items() if k!='histogram'},flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        run(*map(int,arg.split(',')))
