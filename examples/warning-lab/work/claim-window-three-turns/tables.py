"""Build the tables at factor 71 directly. Existing files must agree byte for byte."""
from pathlib import Path
from math import comb,isqrt,lcm
import json
root=Path(__file__).resolve().parent
previous={853,1279,1847,2273,2557,2699,4261,6959,7669,8663,163}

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
namespace Window.Three
open Window.Exponents Window.Hundred Window.Prefix
set_option exponentiation.threshold 32768
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

"""
def end(s):
    return s.rstrip()+"\n\nend Window.Three\n"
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
    P=lcm(*range(1,71)); M=71*P
    seq=[q for q in range(72,11504,71) if all(q%i for i in range(2,isqrt(q)+1))]
    require(len(seq)==19 and seq[-1]==11503,'primes')
    cards=[describe(q) for q in seq+[163,1621]]
    text=head('RecordRows')
    proof='(Window.Hundred.empty _)'
    rows=[];original=[*range(17),32];left=[(r,i) for i in range(1,71) for r in original]
    z=16+18*P
    for c in cards:
        q=c['q'];d=c['d']
        if q not in previous:text+=panel(c)
        if q in seq[:-1]:
            require(M%d==0,q)
            proof=f'(include_one safe{q} {proof})'
            rem=pow(2,z,q)
            x=next(n for n in range(q) if sum(comb(n,j) for j in range(17))%q==rem)
            rows.append([q,x,d])
            left=[(r,i) for r,i in left if (int(c['image'],16)>>pow(2,r+i*P,q))&1]
    require(left==[(16,18)],'extra position')
    text+=f"""
def initialPeriod : ℕ := {P}
def nextPeriod : ℕ := {M}
def extra : ℕ := {z}

def previousTests := [{','.join(f"card{q}" for q in reversed(seq[:-1]))}]
theorem verified : legal 16 previousTests := {proof}

def witnesses : List Entry :=
  [""" + ',\n   '.join('⟨'+','.join(map(str,e))+'⟩' for e in rows)+"""]
theorem relevant : includesAll 11502 71 witnesses :=
  by apply cover_prime;unfold covered;decide +kernel
theorem cycles : consistent 16 nextPeriod extra witnesses :=
  by unfold consistent;decide +kernel
theorem first_filter :
    rejectsExcept initialPeriod 71 (allSee previousTests) [extra]=true := by decide +kernel
"""
    write('TurnTables.lean',end(text))
    write('tables.json',json.dumps(dict(P=str(P),M=str(M),alias=str(z),tables=cards,rows=rows),indent=1))
    print('PASS 18 earlier primes, 1260 nonzero positions, only label 16 copy 18 survives')
    print('PASS 21 tables,',sum(c['q'] for c in cards),'rows, 11 existing tables and 10 new')
if __name__=='__main__':make()
