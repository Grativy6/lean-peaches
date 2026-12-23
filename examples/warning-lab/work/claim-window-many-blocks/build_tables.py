"""Rebuild the witness modules. Each table must pass Lean on its own."""
from pathlib import Path
from math import factorial,comb,lcm,prod
from survey import search, depth
import json

HEADER="""noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option Elab.async false

"""
def listing(name,rs):
    return 'def '+name+' : List ℕ := [\n  '+',\n  '.join(map(hex,rs))+']\n\n'

def parameters(k,rs):
    v=max(sum(depth(x-y) for y in rs if x!=y) for x in rs)
    w=depth(factorial(k))
    m=(2*lcm(*range(1,k+1))).bit_length()
    return v,w,m

def standard(k,rs):
    if len(rs)!=k:raise ValueError(k)
    v,w,m=parameters(k,rs)
    q=2*k+w-v
    if [a%(1<<q) for a in rs if a%(1<<q)<1<<m]!=[2*k+1]:raise ValueError((k,q))
    return listing('rows'+str(k),rs)+f"""theorem only_{k} (n : ℕ) : Extra n {k} ↔ n={2*k+1} :=
  (show Pack {k} {2*k} {v} rows{k} by decide +kernel).only (q:={q}) (m:=2^{m}) (w:={w})
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

"""

GROUPS=[(13,25),(31,63),(65,81),(83,99),(101,117),(119,135)]
def standard_source(data):
    return {'Batch'+str(a)+'.lean':'import DeepList\n'+HEADER+
        ''.join(standard(k,data[k]) for k in range(a,b+1,2) if k not in (91,123))+
        'end Window.OddSurvey\n' for a,b in GROUPS}

def save(path,content):
    out=Path(__file__).resolve().with_name(path)
    raw=content.encode('utf-8')
    if not out.exists():
        with out.open('xb') as f:f.write(raw)
    if out.read_bytes()!=raw:raise ValueError(path)
    print('PASS',path)
def missing(k,rs):
    v,w,_=parameters(k,rs)
    if len(rs)!=k-2:raise ValueError(k)
    e=16
    q=2*k+w-v-e-1
    h=max(depth(prod(x-i for x in rs)) for i in range(3))
    # Identify a quadratic modulo 2^26 at three points.
    residue=[]
    for i in range(3):
        p=prod(x-i for x in rs)
        z=depth(p)
        val=factorial(k)<<i
        if val%(1<<z):raise ValueError("small-value remainder")
        residue.append((-(val>>z)*pow(p>>z,-1,1<<26))%(1<<26))
    a=((residue[1]-residue[0]-1)%(1<<26))//2
    m=(residue[0]-a*a)%(1<<26)
    if any(((i+a)**2+m-y)%(1<<26) for i,y in enumerate(residue)):raise ValueError(residue)
    j,c=depth(m)//2,m>>depth(m)
    return listing('rows'+str(k),rs)+f"""theorem no_square_{k} (y : ℕ) : ¬2^17∣model {a} {m} y := by
  intro dv
  apply square_control {c} (by decide +kernel) (y+{a}) {j}
  exact dvd_trans (Nat.pow_dvd_pow 2 (by decide : 2*{j}+3≤17)) dv

theorem only_{k} (n : ℕ) : Extra n {k} ↔ n={2*k+1} :=
  (show PairPack {k} {2*k} {v} rows{k} by decide +kernel).only (q:={q}) (e:={e}) (h:={h})
    (a:={a}) (m:={m}) (w:={w}) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) no_square_{k} (by decide +kernel) (by decide +kernel) n

"""

def pair_source(data):
    return 'import PairDecision\n'+HEADER+''.join(missing(k,data[k]) for k in (91,123))+'end Window.OddSurvey\n'

if __name__=="__main__":
    data={k:search(k,2*k) for k in range(13,138,2) if k not in (27,29)}
    for name,content in standard_source(data).items():save(name,content)
    save("TwoPairs.lean",pair_source(data))
    if listing("proposed",data[137]) not in Path(__file__).with_name("All137.lean").read_text():
        raise ArithmeticError("137 list")
    print("PASS 137 witnesses in All137.lean")
