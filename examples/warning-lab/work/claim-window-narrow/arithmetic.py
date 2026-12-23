"""Independent binomial count tests. Optional --lean compares the Lean transcript byte by byte."""
from argparse import ArgumentParser
from pathlib import Path
from math import comb
import hashlib
import json

ROOT=Path(__file__).resolve().parent
CASES=[(1,7),(2,6),(3,4),(5,8),(7,12),(8,14),(9,16),(11,20),
       (13,24),(15,28),(16,32),(17,32),(19,36),(21,40),(23,44)]

def need(condition,msg):
    if not condition: raise ValueError(msg)

def total(k,n):
    return sum(comb(n,j) for j in range(min(n,k)+1))

def reply(v):
    return 2*((v & -v).bit_length()-1)+int(v.bit_count()==1)

def csv(xs):return ','.join(map(str,xs))

def investigate(k,stop):
    # Recompute from scratch at each split. Each candidate class is
    # tested directly, with no even/odd shuffling of its parent's tags.
    trace=[f"case {k} {stop}"]
    width=[]; bands=[]; hits=[]; rows=list(range(k+1))
    live=[0];small=1<<(stop+1)
    for d in range(stop+1):
        stride=1<<d
        trace.append(f"level {d}")
        use=[]
        for r in live:
            values=[reply(total(k,r+i*stride)) for i in range(k+1)]
            if len({u//2 for u in values})==1: continue
            use.append(r)
            trace.append(f"cache {r} {csv(values)}")
            n=r+stride
            if n>k and (values[1]&1): hits.append(n)
        width.append(len(use))
        bands.append([r+stride for r in use])
        need(len(use)<=min(k,stride),("width",k,d))
        if k.bit_count()==1:need(width[-1]==min(k,stride),("dyadic",k,d))
        if d<stop:
            for r in use:rows.extend(r+stride*j for j in range(k+1,2*k+2))
            live=use+[r+stride for r in use]
    tags=[reply(total(k,n)) for n in rows]
    trace.extend(("rows "+csv(rows),"tags "+csv(tags),"hits "+csv(hits)))
    need(len(set(rows))==len(rows)==(k+1)*(1+sum(width[:-1])),("ledger",k))
    need(max(rows)<(k+1)<<stop,("reach",k))
    bits=(k*(stop+k)).bit_length()+1
    need(max(tags)<(1<<bits),("size",k))
    m=k.bit_length()-1
    ceiling=(k+1)*((1<<m)+k*(stop-m)) if m<=stop else (k+1)<<stop
    need(len(rows)<=ceiling,("cost",k))
    if stop==2*k-2:need(len(rows)<=2*k**3-k+1,("cubic",k))
    if k.bit_count()==1:need(len(rows)==ceiling,("full",k))
    limit=min(small,1<<14)
    direct=[n for n in range(k+1,limit) if total(k,n).bit_count()==1]
    need(direct==[n for n in hits if n<limit],("direct",k))
    need(sorted(set(hits))==hits,("order",k))
    need(all(n in rows for band in bands for n in band),("cache",k))
    tab=dict(k=k,d=stop,width=width,candidates=sum(width),hits=hits,queries=len(rows),
             cap=ceiling,bits=bits,maxRow=max(rows),beyond=sum(n>=small for n in rows),
             maxTag=max(tags),direct=max(0,limit-k-1))
    return tab,'\n'.join(trace)+'\n'

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--lean',type=Path,help='stdout from lean --run EmitRuns.lean')
    parser.add_argument('--save',type=Path,help='write a new compact summary')
    args=parser.parse_args()
    cases=[];lines=[]
    for k,d in CASES:
        data,transcript=investigate(k,d)
        lines.append(transcript);cases.append(data)
        print(k,d,data['queries'],data['cap'],data['hits'],data['candidates'],data['bits'],
              data['beyond'],data['maxRow'],data['maxTag'])
    stream=''.join(lines).encode('ascii')
    record=dict(cases=cases,trace_sha256=hashlib.sha256(stream).hexdigest())
    if args.lean:
        need(args.lean.read_bytes()==stream,"Lean transcript mismatch")
        print("PASS all levels, active caches, addresses, replies and hit lists matched Lean")
    if args.save:
        with args.save.open("x") as f:json.dump(record,f,indent=2);f.write('\n')
    if (ROOT/"tables.json").exists():
        need(record==json.loads((ROOT/"tables.json").read_bytes()),"Summary mismatch")
    print("PASS",sum(x['queries'] for x in cases),"requests and",sum(x['direct'] for x in cases),
          "direct rows across",len(cases),"cases",record['trace_sha256'])
    for k,rows,expected in [(3,[7,15,23,31],[64,576,2048,4992]),(5,[3,7,11],[8,120,1024])]:
        need(expected==[total(k,n) for n in rows],("shortcut",k))
    print("PASS both premature-stop controls")

if __name__=="__main__":main()
