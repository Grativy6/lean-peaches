"""Propose whole residue tables and lifts. Each retained mask is checked in Lean."""
from pathlib import Path
from math import comb,isqrt,lcm
import json
root=Path(__file__).resolve().parent
plan=[[37,[149,593,1259,1777,1999,2591,2887,3109,3257,3701]],[41,[83,739,821,1231,1559,1723,2297,2543,2789,5659,9349]],[43,[173,947,1291,1549,1721,1979,2237,3011,3527,4129]],[47,[283,659,941,1129,1223,1787,2069,2351,4231,5171,5923,6581]],[7,[491,883,1471,2647,2843,3137]],[53,[107,743,1061,1697,2333,2969,3499,4877,7951,9011]],[59,[709,827,1063,1181,1889,2243,3187,3659,4013,5783,6491]],[61,[367,733,977,1709,2441,3539,4027,4759,5857,6833,8053]],[2,[641,1409,3457,7297,9857]],[67,[1609,1877,2011,3083,4289,4691,5227,6299,6701,8443]],[71,[853,1279,1847,2273,2557,2699,4261,6959,7669,8663,12497]],[73,[293,439,877,1607,1753,3067,3797,5987,6863,8761,9491]],[79,[317,1423,2213,2371,2687,3319,3793,4583,6163,6637,8849,10271]],[3,[163,1783,2593,3079,6481]],[83,[167,997,1163,1993,2657,4649,5147,9463,9629,10459,10957,11621]],[89,[179,1069,2137,2671,3917,4273,4451,5519,6053,7121,7477,9257]],[97,[389,971,1747,3299,3881,4463,4657,5821,10477,11059,11447,12611]]]
start=lcm(*range(1,33))
def require(ok,reason):
    if not ok:raise ValueError(reason)
def write(name,body):
    f=root/name
    b=(body.rstrip()+"\n").encode()
    if f.exists():require(f.read_bytes()==b,f)
    else:
        with f.open("xb") as out:out.write(b)

def describe(q):
    require(16<q<16384 and all(q%i for i in range(2,isqrt(q)+1)),q)
    d=1
    while pow(2,d,q)!=1:d+=1
    vals={sum(comb(n,j) for j in range(17))%q for n in range(q)}
    return dict(q=q,d=d,image=hex(sum(1<<v for v in vals)))
def head(prev):
    return f"""import {prev}

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

"""
def end(s):
    return s.rstrip()+"\n\nend Window.Hundred\n"
def panel(g):
    q,d,img=g['q'],g['d'],g['image']
    s=f'def ink{q} : ℕ := {img}\ndef card{q} : Panel := ⟨{q},{d},ink{q}⟩\n'
    cases=''
    for i in range(0,q,4096):
        size=min(4096,q-i)
        s+=f'theorem slab{q}_{i} : block 15 {q} (2^210) ink{q} {i} {size}=true := by decide +kernel\n'
        use=f'exact read_block slab{q}_{i} room (by omega) '
        if i+size<q:cases+=f'  by_cases at{i} : x < {i+size}\n  · {use}at{i} hx\n'
        else:cases+=f'  {use}hx hx\n'
    s+=f"""
theorem safe{q} : Sound 16 card{q} := by
  have room : ({q}:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime {q} by norm_num, show 16<{q} by decide,
    show 2^{d} ≡ 1 [MOD {q}] by decide +kernel, ?_⟩
  intro x hx
  change x < {q} at hx
"""
    return s+cases+'\n'
def stage(i,m,r,gates,prev):
    text=head(prev)
    proof='(empty _)'
    for g in gates:
        text+=panel(g)
        proof=f'(include_one safe{g["q"]} {proof})'
    cards=','.join(f'card{g["q"]}' for g in reversed(gates))
    text+=f'def group{i} := [{cards}]\n\ntheorem set{i} : legal 16 group{i} := {proof}\n\n'
    text+=f'theorem paid{i} : rejects group{i} {m} {r} initial=true := by decide +kernel\n'
    text+=f'theorem hop{i} (before : Tight {m}) : Tight {m*r} :=\n'
    text+=f'  carry before (d:={r}) (by decide) (by decide) set{i} (by decide) (by decide +kernel) paid{i}\n'
    return end(text)
def main():
    prev="Bridge";m=start;rows=[];gates={};modules=[]
    for i,(r,qs) in enumerate(plan,1):
        local=[]
        for q in qs:
            g=describe(q)
            require(q not in gates and m%g['d']!=0 and m*r%g['d']==0,q)
            gates[q]=g
            local.append(g)
        name=f"Hop{i:02}"
        write(name+".lean",stage(i,m,r,local,prev))
        modules.append(name);prev=name
        rows.append(dict(period=str(m),factor=r,primes=qs))
        m*=r
    require(m==lcm(*range(1,101)),"endpoint")
    write("tables.json",json.dumps(dict(start=str(start),final=str(m),stages=rows,tables=list(gates.values())),indent=1))
    print("PASS",len(gates),"prime tables,",sum(gates),"rows,",len(rows),"lifts reaching",m)
    print(' '.join(modules))
if __name__=="__main__":main()
