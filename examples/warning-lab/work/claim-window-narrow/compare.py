"""Check the shorter reader against exact counts and the old address filter."""
from arithmetic import ROOT,CASES,need,investigate,total,csv
from argparse import ArgumentParser
from pathlib import Path
import hashlib,json

def short(k,limit):
    tab,text=investigate(k,limit)
    q=dict(line.split(' ',1) for line in text.splitlines() if line.startswith(('rows ','tags ')))
    old=list(map(int,q['rows'].split(',')))
    replies=dict(zip(old,map(int,q['tags'].split(',')),strict=True))
    d=limit+1-k.bit_length()
    N=1<<k.bit_length()
    fence=1<<(limit+1)
    addresses=[x for x in old if x<fence]
    split=(k+1)<<d
    standard=[x for x in addresses if x<split]
    tail=[x for x in addresses if x>=split]
    yes=[x for x in addresses if x>k and (replies[x]&1)]
    need(sorted(yes)==tab['hits'],"a true positive went missing")
    lights=[replies[x]&1 for x in tail]
    need(len(standard)==(k+1)*(1+sum(tab['width'][:d])),"standard")
    need(len(tail)==(N-k-1)*tab['width'][d],"extras")
    cost=(k*(d+k)).bit_length()+1
    need(max(replies[x] for x in standard)<(1<<cost),"range")
    shell=min(k.bit_length(),d)
    cap=(k+1)*((1<<shell)+k*(d-shell))+(N-k-1)*k
    need(len(addresses)<=cap,"price")
    if k.bit_count()==1 or k==17:need(len(addresses)==cap,"tight")
    if (k+1).bit_count()==1:need(not tail,"empty tail")
    for x in tail:
        need((total(k,x).bit_count()==1)==bool(replies[x]&1),"recheck flag")
    need(len(set(addresses))==len(addresses)==tab['queries']-tab['beyond'],"addresses")
    line=[f"case {k} {d} {N}","rows "+csv(addresses),"flags "+csv(lights),"hits "+csv(sorted(yes))]
    row=dict(k=k,limit=limit,d=d,slots=N,regular=len(standard),tail=len(tail),queries=len(addresses),
             bits=cost,totalBits=cost*len(standard)+len(tail),cap=cap,maxRow=max(addresses),hits=tab['hits'])
    return row,'\n'.join(line)+'\n'

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--lean",type=Path,help="stdout from lean --run EmitClosed.lean")
    parser.add_argument("--save",type=Path)
    args=parser.parse_args()
    cases=[];traces=[]
    for k,limit in CASES:
        data,line=short(k,limit);traces.append(line);cases.append(data)
        print(data)
    stream=''.join(traces).encode('ascii')
    record=dict(cases=cases,trace_sha256=hashlib.sha256(stream).hexdigest())
    if args.lean:
        need(args.lean.read_bytes()==stream,"Short transcript")
        print("PASS all clipped Lean addresses, terminal flags and hit lists")
    if args.save:
        with args.save.open("x") as f:json.dump(record,f,indent=2);f.write('\n')
    if (ROOT/"inside.json").exists():
        need(record==json.loads((ROOT/"inside.json").read_bytes()),"Summary mismatch")
    print("PASS",sum(x['queries'] for x in cases),"inside,",sum(x['tail'] for x in cases),
          "one-bit replies,",len(cases),"cases",record['trace_sha256'])

if __name__=="__main__":main()
