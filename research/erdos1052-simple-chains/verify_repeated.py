"""Certify the uniform mark bound for a finite donor range using a tree estimate and separate SAT checks."""
import argparse
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import hashlib, json,subprocess,tempfile
from repeated_capacity import run
from binary_sat import model

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cadical",type=Path)
    parser.add_argument("checker",type=Path)
    parser.add_argument("manifest",type=Path)
    limits={10**10:(6,10052),10**12:(7,80032)}
    parser.add_argument("--limit",type=int,choices=limits,default=10**10)
    args=parser.parse_args()
    solver,checker=args.cadical.resolve(),args.checker.resolve()
    limit=args.limit
    cutoff,count=limits[limit]
    independent_bases=[b for b in range(3,isqrt(limit)+1,2)
                       if all(b%d for d in range(3,isqrt(b)+1,2))]
    expected={b**e for b in independent_bases for e in range(2,26) if b**e<=limit}
    # For b>=3 this covers every candidate exponent.
    assert 3**26>limit
    covered=set(); entries=[]; witness=None
    with tempfile.TemporaryDirectory() as temp:
        cnf=Path(temp)/"trial.cnf";proof=Path(temp)/"trial.lrat"
        for b,e,v,fs,children,bound in run(limit):
            assert v==b**e and prod(fs)==v+1 and v not in covered
            covered.add(v)
            @lru_cache(None)
            def naive(t):
                return sum(max(1,naive(q)) for q,k in Counter(children[t]).items() if q>=7 and k==1)
            upper=sum(naive(t) for t,k in Counter(fs).items() if t>=7 and k==1)
            if upper>cutoff:
                f,*_=model(fs,children,cutoff+1,b)
                data=f.data();cnf.write_bytes(data)
                result=subprocess.run([solver,"-q","--lrat",cnf,proof],capture_output=True)
                assert result.returncode==20
                subprocess.run([checker,cnf,proof],check=True,stdout=subprocess.DEVNULL)
                entries.append([b,e,upper,hashlib.sha256(data).hexdigest()])
            if bound==cutoff and (witness is None or v<witness["value"]):
                f,simple,marked,rows=model(fs,children,cutoff,b);cnf.write_bytes(f.data())
                result=subprocess.run([solver,"-q",cnf],capture_output=True,text=True)
                assert result.returncode==10
                assignment={int(x) for l in result.stdout.splitlines() if l.startswith("v ")
                            for x in l[2:].split() if int(x)>0}
                P={q for q,i in simple.items() if i in assignment}
                U={q for q,i in marked.items() if i in assignment}
                supplied=Counter()
                for p in P:supplied.update(rows[p])
                seeds=Counter(fs)
                assert b not in P and not P&U and len(U)==cutoff
                assert all(supplied[q]+seeds[q]==1 for q in P)
                assert all(supplied[q]==1 for q in U)
                witness=dict(value=v,base=b,exponent=e,simple=sorted(P),marks=sorted(U))
    assert covered==expected and len(expected)==count and witness
    args.manifest.write_text(json.dumps(dict(tested=len(covered),direct=len(covered)-len(entries),
                                            certificates=entries,witness=witness),indent=1)+"\n")
    print(len(covered),"prime powers;",len(entries),"LRAT certificates; witness",witness)
if __name__=="__main__":
    main()
