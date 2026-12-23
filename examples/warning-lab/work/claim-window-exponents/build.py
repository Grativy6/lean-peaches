"""Exact integer constructor. Output tables are proposed to Lean and rechecked there."""
from pathlib import Path
from math import isqrt,comb,lcm
import json
root=Path(__file__).resolve().parent
plan={"base":[29,37,53,67,71,131,97,199,181,353,211,421,313,463,521,281,433,547,673,661,859,1009,881,577,1093,937,2311,1429,3169,2003,2017,4993,8737],"stages":[[2,[193,449,1153]],[3,[271,811,757,2377,3511]],[5,[101,251,401,701,1051,2801,4801]],[17,[103,137,239,307,443,613,919,953,1021,1123,2857]],[19,[571,419,647,761,1217,1483,1901,2927,2129]],[23,[47,139,277,599,691,967,829,1289,1013,1151,2531]],[29,[59,233,349,523,929,1451,1567,1741,2437,3307,9281]],[31,[311,373,1303,1117,1489,1861,2729,3907,2357,2791]]]}
start=720720
old=[*range(17),32]
def need(x,why):
    if not x:raise ValueError(why)
def keep(file,s):
    data=(s.rstrip()+'\n').encode()
    p=root/file
    if not p.exists():
        with p.open("xb") as f:f.write(data)
    need(p.read_bytes()==data,file)
def info(q):
    need(q>16 and all(q%i for i in range(2,isqrt(q)+1)),q)
    vals={sum(comb(n,i) for i in range(17))%q for n in range(q)}
    d=1
    while pow(2,d,q)!=1:d+=1
    support=sum(1<<r for r in vals)
    mask=sum(1<<i for i in range(d) if pow(2,i,q) in vals)
    return dict(q=q,d=d,image=hex(support),mask=hex(mask),size=len(vals),allowed=mask.bit_count())
def begin(prev):
    return f"""import {prev}
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

"""
def end(s):return s+"\nend Window.Exponents\n"
def declare(data):
    q,d,I,M=(data[x] for x in ['q','d','image','mask'])
    out=f'def gate{q} : Meter := ⟨{q},{d},{M}⟩\ndef support{q} : ℕ := {I}\n\n'
    pieces=[]
    for role,N in [('row',q),('column',d)]:
        tail=(f'16 {q} support{q}' if role=='row' else f'{q} support{q} gate{q}.mask')
        for at in range(0,N,1024):
            L=min(1024,N-at)
            out+=f"theorem {role}{q}_{at} : {role}OK {tail} {at} {L}=true := by decide +kernel\n"
        pieces.append('  · intro i hi\n')
        for at in range(0,N,1024):
            L=min(1024,N-at)
            push=f'exact {role}_part {role}{q}_{at} (by omega) '
            if at+L<N:
                pieces[-1]+=f'    by_cases cut{at} : i < {at+L}\n    · {push}cut{at}\n'
            else:pieces[-1]+=f'    {push}hi\n'
    out+=f'\ntheorem safe{q} : Honest 16 gate{q} := by\n'
    out+=f'  refine make (q:={q}) (d:={d}) (image:=support{q}) (mask:=gate{q}.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_\n'
    out+=''.join(pieces)+'\n'
    return out

def list_code(i,qs):
    recur='(nil_safe _)'
    for q in reversed(qs):recur=f'(safe_push safe{q} {recur})'
    return f'def set{i} : List Meter := ['+','.join(f'gate{q}' for q in qs)+']\n\n'+f'theorem safeSet{i} : Safe 16 set{i} :=\n  {recur}\n\n'
def build():
    base=plan['base'];stages=plan['stages']
    allrows={};parts=[]
    prev="Repeats"
    for i,(factor,qs) in enumerate([[1,base]]+stages):
        size=0;buf=begin(prev)
        for q in qs:
            need(q not in allrows,'duplicate')
            data=info(q)
            if size+q>8500 and size>3000:
                prev=f'Meters{len(parts):02}';parts.append(prev)
                keep(prev+'.lean',end(buf))
                size=0;buf=begin(prev)
            allrows[q]=data
            buf+=declare(data)
            size+=q
        buf+=list_code(i,qs)
        prev=f'Meters{len(parts):02}';parts.append(prev)
        keep(prev+'.lean',end(buf))
    keep('tables.json',json.dumps(dict(plan=plan,gates=list(allrows.values()),modules=parts),indent=1))
    print('PASS',len(allrows),'meters',sum(allrows),'rows',sum(row['d'] for row in allrows.values()),'exponent positions',len(parts),'modules')
    print(' '.join(parts))
if __name__=='__main__':build()
