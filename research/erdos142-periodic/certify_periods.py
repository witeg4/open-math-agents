"""Regenerate and check the finite upper bound one case at a time."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
from periodic_search import encode

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('solver',type=Path)
    parser.add_argument('checker',type=Path)
    parser.add_argument('scratch',type=Path)
    parser.add_argument('--periods',nargs=2,type=int,default=[27,39])
    parser.add_argument('--goal',type=int,default=65)
    parser.add_argument('--seconds',type=int,default=100)
    parser.add_argument('--changes',type=int,default=1)
    parser.add_argument('--reuse',nargs='*',type=Path,default=[])
    args=parser.parse_args()
    args.scratch.mkdir(exist_ok=True)
    manifest=args.scratch/'manifest.jsonl'
    verified=set()
    for previous in [manifest,*args.reuse]:
        if previous.exists():
            for line in previous.read_text().splitlines():
                rec=json.loads(line)
                if rec['goal']<=args.goal:
                    verified.add((rec['period'],tuple(rec['flips']),args.goal))
    cnf=args.scratch/'case.cnf'
    proof=args.scratch/'case.lrat'
    for p in range(args.periods[0],args.periods[1]+1):
        for h in range(args.changes+1):
            for flips in itertools.combinations(range(117-p),h):
                if tuple(sorted(117-p-1-i for i in flips))<flips:continue
                if (p,flips,args.goal) in verified:continue
                formula,_=encode(117,5,p,set(flips),args.goal)
                text=formula.dimacs()
                cnf.write_text(text)
                run=subprocess.run([str(args.solver.resolve()),'-q','--lrat','-t',str(args.seconds),
                                    str(cnf),str(proof)],capture_output=True)
                if run.returncode!=20:
                    print(p,flips,'unchecked',run.returncode,flush=True)
                    continue
                check=subprocess.run([str(args.checker.resolve()),str(cnf),str(proof)],capture_output=True)
                if check.returncode:raise RuntimeError(check.stdout+check.stderr)
                rec={'period':p,'flips':flips,'goal':args.goal,'cnfSha256':hashlib.sha256(text.encode()).hexdigest(),
                     'clauses':len(formula.clauses),'certificateBytes':proof.stat().st_size}
                with manifest.open('a') as output:output.write(json.dumps(rec,separators=(',',':'))+'\n')
                print(p,flips,'verified',proof.stat().st_size,flush=True)

if __name__=='__main__':main()
