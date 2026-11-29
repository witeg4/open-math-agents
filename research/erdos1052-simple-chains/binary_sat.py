"""Independently certify each binary capacity with a SAT witness and an LRAT refutation."""
import argparse
from collections import Counter, defaultdict
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

from binary_capacity import capacity, read_data


class Formula:
    def __init__(self):
        self.last=1
        self.clauses=[[1]]

    def atom(self):
        self.last+=1
        return self.last

    def add(self,*clause):
        self.clauses.append(list(clause))

    def one_when(self,guard,constant,terms):
        if constant>=2:
            self.add(-guard)
            return
        eligible=[]
        for var,weight in terms:
            if constant or weight!=1:
                self.add(-guard,-var)
            else:
                eligible.append(var)
        if constant==0:
            self.add(-guard,*eligible)
            for v,w in combinations(eligible,2):
                self.add(-guard,-v,-w)

    def at_least(self,variables,k):
        previous=[1]+[-1]*k
        for x in variables:
            current=[1]
            for j in range(1,k+1):
                a,b=previous[j],previous[j-1]
                v=self.atom()
                self.add(-a,v)
                self.add(-x,-b,v)
                self.add(-v,a,x)
                self.add(-v,a,b)
                current.append(v)
            previous=current
        self.add(previous[k])

    def data(self):
        return (f"p cnf {self.last} {len(self.clauses)}\n"+
                "".join(" ".join(map(str,c))+" 0\n" for c in self.clauses)).encode()


def model(initial,children,k,repeated_base=None):
    seeds=Counter(initial)
    rows={}
    nodes={q for q in initial if q>=7}
    todo=[q for q in nodes if seeds[q]==1]
    while todo:
        t=todo.pop()
        if t in rows:
            continue
        row=Counter(v for v in children[t] if v>=7)
        rows[t]=row
        nodes.update(row)
        todo.extend(q for q,e in row.items() if e==1)
    formula=Formula()
    simple={q:formula.atom() for q in sorted(nodes)}
    marked={q:formula.atom() for q in sorted(nodes)}
    donors=defaultdict(list)
    for t,row in sorted(rows.items()):
        for q,e in sorted(row.items()):
            donors[q].append((simple[t],e))
    for q in sorted(nodes):
        if q==repeated_base or q not in rows:
            formula.add(-simple[q])
        formula.one_when(simple[q],seeds[q],donors[q])
        formula.add(-simple[q],-marked[q])
        formula.one_when(marked[q],0,donors[q])
    formula.at_least(marked.values(),k)
    return formula,simple,marked,rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cadical",type=Path)
    parser.add_argument("lrat_checker",type=Path)
    parser.add_argument("manifest",type=Path)
    args=parser.parse_args()
    solver,checker=args.cadical.resolve(),args.lrat_checker.resolve()
    roots,children=read_data()
    with tempfile.TemporaryDirectory() as temp, args.manifest.open("w") as out:
        cnf,proof=Path(temp)/"case.cnf",Path(temp)/"case.lrat"
        for a,fs in sorted(roots.items()):
            bound=capacity(fs,children)
            for k in (bound,bound+1):
                formula,simple,marked,rows=model(fs,children,k)
                data=formula.data()
                cnf.write_bytes(data)
                if k==bound:
                    result=subprocess.run([solver,"-q",cnf],capture_output=True,text=True)
                    assert result.returncode==10
                    assignment={int(v) for line in result.stdout.splitlines() if line.startswith("v ")
                                for v in line[2:].split() if int(v)>0}
                    chosen={p for p,i in simple.items() if i in assignment}
                    marks={p for p,i in marked.items() if i in assignment}
                    incoming=Counter()
                    for p in chosen:
                        incoming.update(rows[p])
                    binary=Counter(fs)
                    assert all(binary[p]+incoming[p]==1 for p in chosen)
                    assert all(incoming[p]==1 for p in marks)
                    assert len(marks)==bound and chosen.isdisjoint(marks)
                else:
                    result=subprocess.run([solver,"-q","--lrat",cnf,proof],capture_output=True)
                    assert result.returncode==20
                    subprocess.run([checker,cnf,proof],check=True,stdout=subprocess.DEVNULL)
                    out.write(json.dumps(dict(a=a,bound=bound,cnf_sha256=hashlib.sha256(data).hexdigest(),
                                              simple=sorted(chosen),marked=sorted(marks)))+"\n")
                    out.flush()
    print("Verified",len(roots),"relaxed witnesses and LRAT upper bounds.")

if __name__=="__main__":
    main()
