from collections import Counter
from math import prod
from pathlib import Path
import json
def factor(n):
    result={};p=2
    while p*p<=n:
        while n%p==0:result[p]=result.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:result[n]=result.get(n,0)+1
    return result
def eligible(n):
    fs=factor(n);assert prod(p**a+1 for p,a in fs.items())==2*n
    simple=[p for p,a in fs.items() if p>2 and a==1]
    repeated=[p for p,a in fs.items() if p>2 and a>1]
    out={}
    for q in repeated:
        if q<5:continue
        ordinary=[p for p in simple if (p+1)%q==0]
        multiple=[p for p in repeated if p!=q and pow(p,fs[p],q)==q-1]
        if len(ordinary)>=2 and multiple:out[q]=[ordinary,multiple]
    return fs,simple,repeated,out
for n in (6,60,90,87360,146361946186458562560000):
    fs,s,r,res=eligible(n)
    print(n,len(s),r,res,fs)
