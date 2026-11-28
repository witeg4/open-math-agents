"""Search finite progression-free sets using a periodic word and prescribed flips.

Positions and bonds are zero based. A flip at i means x[i] differs from
x[i+p]. Every other bond at distance p has equal endpoints.
"""
import argparse
from collections import Counter
from pathlib import Path
import itertools
import subprocess

class Formula:
    def __init__(self, count):
        self.count = count
        self.clauses = []
    def fresh(self):
        self.count += 1
        return self.count
    def add(self, *lits):
        self.clauses.append(tuple(lits))
    def at_most(self, leaves, limit):
        if limit < 0:
            self.add()
            return
        if sum(w for _, w in leaves) <= limit:
            return
        cap = limit + 1
        level = [{min(w,cap):lit} for lit,w in leaves if w]
        while len(level)>1:
            merged = []
            for j in range(0,len(level)-1,2):
                a,b = level[j:j+2]
                sums = sorted(set(a)|set(b)|{min(x+y,cap) for x in a for y in b})
                out = {s:self.fresh() for s in sums}
                for x,v in a.items(): self.add(-v,out[x])
                for y,v in b.items(): self.add(-v,out[y])
                for x,v in a.items():
                    for y,w in b.items(): self.add(-v,-w,out[min(x+y,cap)])
                merged.append(out)
            if len(level)%2: merged.append(level[-1])
            level=merged
        self.add(-level[0][cap])
    def dimacs(self):
        return 'p cnf %d %d\n'%(self.count,len(self.clauses))+''.join(' '.join(map(str,c))+' 0\n' for c in self.clauses)

def progression_rows(n,k):
    return [tuple(a+i*d for i in range(k)) for d in range(1,(n-1)//(k-1)+1) for a in range(n-(k-1)*d)]

def encode(n,k,p,flips,goal):
    assert 1<=p<=n and k>=2 and all(0<=f<n-p for f in flips)
    positions=[]
    for i in range(n):
        if i<p: positions.append(i+1)
        else: positions.append(positions[i-p] * (-1 if i-p in flips else 1))
    f=Formula(p)
    rows=set()
    for points in progression_rows(n,k):
        lits=frozenset(-positions[i] for i in points)
        if not any(-v in lits for v in lits): rows.add(lits)
    for row in sorted(rows,key=lambda r:(len(r),sorted(r))):
        f.add(*sorted(row))
    counts=Counter(positions)
    offset=0
    leaves=[]
    for v in range(1,p+1):
        a,b=counts[v], counts[-v]
        offset+=min(a,b)
        if a!=b: leaves.append((-v if a>b else v,abs(a-b)))
    f.at_most(leaves,n-goal-offset)
    return f,positions

def verify(n,k,p,flips,goal,mask):
    word=[bool(mask>>i&1) for i in range(n)]
    return (mask.bit_length()<=n and sum(word)>=goal
        and {i for i in range(n-p) if word[i]!=word[i+p]}==set(flips)
        and not any(all(word[i] for i in row) for row in progression_rows(n,k)))

def solve(solver,folder,n,k,p,flips,goal,seconds,proof=False):
    f,positions=encode(n,k,p,set(flips),goal)
    key='%d-%d-%d-%s-%d'%(n,k,p,'_'.join(map(str,flips)) or 'base',goal)
    cnf=folder/(key+'.cnf')
    cnf.write_text(f.dimacs())
    cmd=[str(solver),'-q','-t',str(seconds)]
    if proof: cmd+=['--lrat','--no-binary']
    cmd.append(str(cnf))
    if proof:cmd.append(str(folder/(key+'.lrat')))
    proc=subprocess.run(cmd, text=True, capture_output=True)
    if proc.returncode==20: return 'UNSAT',None
    if proc.returncode==0: return 'UNKNOWN',None
    if proc.returncode!=10: raise RuntimeError(proc.stderr+proc.stdout[:400])
    model={int(v) for line in proc.stdout.splitlines() if line.startswith('v ') for v in line[2:].split()}
    mask=sum(1<<i for i,v in enumerate(positions) if v in model)
    if not verify(n,k,p,flips,goal,mask): raise AssertionError('invalid model')
    return 'SAT',mask

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('solver',type=Path)
    ap.add_argument('folder',type=Path)
    ap.add_argument('--range',nargs=2,type=int,default=[24,59])
    ap.add_argument('--size',type=int,default=117)
    ap.add_argument('--length',type=int,default=5)
    ap.add_argument('--goal',type=int,default=69)
    ap.add_argument('--seconds',type=int,default=3)
    ap.add_argument('--changes',type=int,default=0)
    ap.add_argument('--proof',action='store_true')
    a=ap.parse_args()
    a.folder.mkdir(exist_ok=True)
    for p in range(a.range[0],a.range[1]+1):
        for flips in itertools.combinations(range(a.size-p),a.changes):
            reflect=tuple(sorted(a.size-p-1-i for i in flips))
            if reflect<flips:continue
            result,mask=solve(a.solver,a.folder,a.size,a.length,p,flips,a.goal,a.seconds,a.proof)
            print(p,flips,result,hex(mask) if mask is not None else '',flush=True)
