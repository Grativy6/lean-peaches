"""Build small witnesses for the mixed exponent classes. The Lean replay checks each one."""
from pathlib import Path
import json,sys,runpy,hashlib,math
root=Path(__file__).resolve().parent
template=root/'prior'/'certify.py'
if not template.exists():template=root.parent/'claim-window-signs'/'certify.py'
if hashlib.sha256(template.read_bytes()).hexdigest()!='252daac397100e8d08029d1391f4678e4191235a4520c6f1a3c69dc9f934beca':
    raise RuntimeError("changed constructor")
code=runpy.run_path(str(template))
def write(name,body):
    p=root/name
    raw=(body.rstrip()+"\n").encode()
    if p.exists():
        if p.read_bytes()!=raw:raise ValueError(name)
    else:
        with p.open("xb") as f:f.write(raw)
# Inner key is p. Values are the start, the cycle length and one modulus per class.
plans={
 "2": {
  "3": [
   2,
   1,
   [
    37
   ]
  ],
  "5": [
   2,
   1,
   [
    401
   ]
  ],
  "7": [
   4,
   1,
   [
    115249
   ]
  ],
  "11": [
   3,
   1,
   [
    15973
   ]
  ],
  "13": [
   1,
   1,
   [
    79
   ]
  ],
  "17": [
   1,
   1,
   [
    953
   ]
  ],
  "23": [
   1,
   1,
   [
    277
   ]
  ],
  "29": [
   2,
   1,
   [
    13457
   ]
  ],
  "31": [
   1,
   1,
   [
    373
   ]
  ],
  "41": [
   1,
   1,
   [
    821
   ]
  ],
  "43": [
   1,
   1,
   [
    173
   ]
  ],
  "73": [
   1,
   1,
   [
    293
   ]
  ],
  "89": [
   2,
   2,
   [
    3739,
    37
   ]
  ],
  "127": [
   1,
   1,
   [
    509
   ]
  ],
  "307": [
   1,
   1,
   [
    14737
   ]
  ],
  "5693": [
   1,
   1,
   [
    6467249
   ]
  ],
  "8191": [
   1,
   1,
   [
    589753
   ]
  ]
 },
 "3": {
  "2": [
   8,
   2,
   [
    6337,
    6337
   ]
  ],
  "5": [
   3,
   1,
   [
    2251
   ]
  ],
  "7": [
   2,
   1,
   [
    883
   ]
  ],
  "11": [
   1,
   1,
   [
    67
   ]
  ],
  "13": [
   1,
   1,
   [
    53
   ]
  ],
  "17": [
   1,
   1,
   [
    307
   ]
  ],
  "23": [
   1,
   1,
   [
    10627
   ]
  ],
  "31": [
   2,
   1,
   [
    17299
   ]
  ],
  "89": [
   1,
   1,
   [
    3739
   ]
  ]
 }
}
def header(deps):
    return ''.join('import '+f+'\n' for f in deps.split())+'''
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Signs
set_option exponentiation.threshold 400000
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

'''
def save(name,body):write(name+'.lean',body+'\nend Window.Cofactor\n')
def main():
    cells=[]
    primes=set()
    dep='MixedCycle'
    for a,panel in plans.items():
        a=int(a)
        ps=list(map(int,panel))
        for group in range(0,len(ps),5):
            text=header(dep)
            dep='Family'+str(a)+'Part'+str(group//5+1)
            for p in ps[group:group+5]:
                start,length,moduli=panel[str(p)]
                if length!=len(moduli):raise ValueError(p)
                for i,q in enumerate(moduli):
                    y=a*p**(start+i)
                    d=math.gcd(q-1,y*(p**length-1))
                    z=pow(2,y,q)
                    if pow(2,d,q)!=1 or pow(2,y*p**length,q)!=z:raise ValueError((q,d,z))
                    cells.append(dict(a=a,p=p,start=start,T=length,i=i,q=q,d=d,z=z))
                    if q not in primes:
                        text+=f'theorem modPrime{q} : Nat.Prime {q} := by norm_num\n\n'
                        primes.add(q)
                    text+=code['declaration'](q,z)+'\n'
                    name=f'reject{q}_{z}'
                    text+=(f'theorem next{a}_{p}_{i} (n m : ℕ) : ways n 16 ≠ 2^({a} * {p}^({start}+{i}+{length}*m)) := by\n'
                        +f'  exact exclude (a:={a}) (p:={p}) (i:={start}+{i}) (t:={length}) {q} {d} {z} {name}\n'
                        +f'    modPrime{q} {name}_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) m n\n\n')
                text+=f'theorem omit{a}_{p} (n e : ℕ) (large : Long {a} {p} e) : ways n 16 ≠ 2^({a}*{p}^e) := by\n'
                text+=f'  have le : {start}≤e := first_step (u:={start-1}) (by decide) large (by decide)\n'
                text+=f'  have b := Nat.mod_lt (e-{start}) (by decide : 0<{length})\n'
                for i in range(length):
                    if i+1<length:text+=f'  by_cases h{i} : (e-{start})%{length}={i}\n  · '
                    else:text+=f'  have h{i} : (e-{start})%{length}={i} := by omega\n  '
                    text+=f'rw [take_class {start} {length} {i} e le h{i}];exact next{a}_{p}_{i} n _\n'
                text+='\n'
            save(dep,text)
    write('classes.json',json.dumps(cells,indent=1))
    print('PASS',len(cells),'identities for',sum(map(len,plans.values())),'families and',len(primes),'moduli')
if __name__=='__main__':main()
