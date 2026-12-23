"""Build the final four prime families directly. Existing files must agree byte for byte."""
from pathlib import Path
from math import comb,isqrt,lcm
import json
root=Path(__file__).resolve().parent
plans=[(97,12611),(101,11717),(103,15451),(107,17977)]
previous=[389,971,1747,3299,3881,4463,4657,5821,10477,11059,11447,12611]

def require(ok,reason):
    if not ok:raise ValueError(reason)
def write(name,body):
    f=root/name
    b=(body.rstrip()+"\n").encode()
    if f.exists():require(f.read_bytes()==b,f)
    else:
        with f.open("xb") as out:out.write(b)

def describe(q):
    require(16<q<32768 and all(q%i for i in range(2,isqrt(q)+1)),q)
    d=1
    while pow(2,d,q)!=1:d+=1
    vals={sum(comb(n,j) for j in range(17))%q for n in range(q)}
    return dict(q=q,d=d,image=hex(sum(1<<v for v in vals)))
def head(prev):
    return f"""import {prev}

noncomputable section
namespace Window.Prefix
open Window.Exponents Window.Hundred
set_option exponentiation.threshold 32768
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

"""
def end(s):
    return s.rstrip()+"\n\nend Window.Prefix\n"
def panel(g):
    q,d,img=g['q'],g['d'],g['image']
    s=f'def ink{q} : ℕ := {img}\ndef card{q} : Panel := ⟨{q},{d},ink{q}⟩\n'
    cases=''
    for i in range(0,q,4096):
        size=min(4096,q-i)
        s+=f'theorem slab{q}_{i} : block 15 {q} (2^225) ink{q} {i} {size}=true := by decide +kernel\n'
        use=f'exact read_block slab{q}_{i} room (by omega) '
        if i+size<q:cases+=f'  by_cases at{i} : x < {i+size}\n  · {use}at{i} hx\n'
        else:cases+=f'  {use}hx hx\n'
    s+=f"""
theorem safe{q} : Sound 16 card{q} := by
  have room : ({q}:ℕ)^15<2^225 := by decide +kernel
  refine ⟨show Nat.Prime {q} by norm_num, show 16<{q} by decide,
    show 2^{d} ≡ 1 [MOD {q}] by decide +kernel, ?_⟩
  intro x hx
  change x < {q} at hx
"""
    return s+cases+'\n'

def make():
    history=[];before="AtHundred"
    for f,last in plans:
        P=lcm(*range(1,f));N=P*f
        require(N==lcm(*range(1,f+1)),f)
        qs=[q for q in range(f+1,last+1,f) if all(q%i for i in range(2,isqrt(q)+1))]
        require(qs[-1]==last and all(pow(2,P,q)!=1 and pow(2,N,q)==1 for q in qs),f)
        text=head(before)
        proof="(Window.Hundred.empty _)"
        left=[(r,t) for r in [*range(17),32] for t in range(1,f)]
        ps=[]
        for q in qs:
            g=describe(q)
            if q==last:
                require(len(left)==1,'expected a single remainder')
                r,i=left[0];bad=r+P*i
            left=[(r,i) for r,i in left if int(g['image'],16)>>pow(2,r+P*i,q)&1]
            ps.append(g)
            if q not in previous:text+=panel(g)
            proof=f'(include_one safe{q} {proof})'
        require(not left,'missing')
        before=f"Watch{f}"
        text+=f'def family{f} := ['+','.join(f"card{q}" for q in reversed(qs))+']\n'
        text+=f'theorem legal{f} : legal 16 family{f} := {proof}\n'
        text+=f'theorem blocks{f} : rejects family{f} {P} {f} initial=true := by decide +kernel\n'
        rows=[]
        for g in ps[:-1]:
            q=g['q']
            x=next(x for x in range(q) if sum(comb(x,j) for j in range(17))%q==pow(2,bad,q))
            rows.append([q,x,g['d']])
        write(before+'.lean',end(text))
        history.append(dict(f=f,lo=str(P),hi=str(N),r=r,i=i,extra=str(bad),last=last,
                    residue=pow(2,bad,last),checks=ps,rows=rows))
        print('PASS',f,len(qs),'primes. Until',last,'label',r,'copy',i,'survives.')
    write("families.json",json.dumps(history,indent=1))
if __name__=="__main__":make()
