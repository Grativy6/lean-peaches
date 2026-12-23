"""Construct exact identities for missing binomial residues. Lean checks the identities."""
from pathlib import Path
import math,sys,json
from functools import lru_cache
root=Path(__file__).resolve().parent
def ask(ok,label):
    if not ok:raise ValueError(label)
def keep(name,text):
    f=root/name
    data=(text.rstrip()+"\n").encode()
    if not f.exists():
        with f.open("xb") as h:h.write(data)
    ask(data==f.read_bytes(),name)

def norm(A,p):
    r=[x%p for x in A]
    while r and not r[-1]:r.pop()
    return r

def add(A,B,p,sign=1):
    C=[0]*max(len(A),len(B))
    for i,x in enumerate(A):C[i]+=x
    for i,x in enumerate(B):C[i]+=sign*x
    return norm(C,p)

def mul(A,B,p):
    C=[0]*(len(A)+len(B))
    for j,b in enumerate(B):
        for i,a in enumerate(A):C[i+j]+=a*b
    return norm(C,p)

def split(A,B,p):
    r=A[:]
    C=[0]*max(0,len(A)-len(B)+1)
    t=pow(B[-1],-1,p)
    while len(r)>=len(B):
        j=len(r)-len(B)
        C[j]=(r[-1]*t)%p
        r=add(r,[0]*j+[C[j]*b for b in B],p,-1)
    return C,r

def problem(q,z):
    fall=total=[1]
    for k in range(16):
        fall=mul(fall,[-k,1],q)
        total=add(mul([k+1],total,q),fall,q)
    return add(total,[math.factorial(16)*z],q,-1)

def certificate(q,z):
    f=problem(q,z);u=[0,1];steps=[]
    for bit in bin(q)[3:]:
        bit=int(bit)
        t,u=split([0]*bit+mul(u,u,q),f,q)
        steps.append((bool(bit),t,u))
    R=add(u,[0,1],q,-1)
    a,b,v,w=f,R,[],[1]
    while b:
        t,r=split(a,b,q)
        a,b,v,w=b,r,w,add(v,mul(t,w,q),q,-1)
    ask(len(a)==1,(q,z,'has a root'))
    v=mul(v,[pow(a[0],-1,q)],q)
    w,r=split(add(mul(v,R,q),[1],q,-1),f,q)
    ask(not r,(q,z,'residual'))
    return steps,v,w

def arr(xs):
    return '['+','.join(str(i) for i in xs)+']'
def declaration(q,z):
    steps,v,w=certificate(q,z)
    name='reject'+str(q)+'_'+str(z)
    walk=',\n    '.join('('+str(b).lower()+','+arr(t)+','+arr(r)+')' for b,t,r in steps)
    return (f'def {name} : Note :=\n  ([{walk}],\n    {arr(v)},{arr(w)})\n\n'
            +f'theorem {name}_checked : verifies {q} 16 {z} {name}=true := by decide +kernel\n')
def intro(imp):
    return ('import '+imp+'\nnoncomputable section\nnamespace Window.Signs\nopen Window.K Window.Warning Window.Inside Finset\n\n'
            +'set_option maxRecDepth 8192\nset_option maxHeartbeats 5000000\n\n')
def seal(text):
    return text.rstrip()+'\n\nend Window.Signs\n'

# A, L and the factors of q-1 used for the power comparison.
# One row per index i from 0 through L-1, handling a=A+i+L*m.
panel={
 2:(8,10,[(7937,3968),(353,88),(7937,3968),(7937,3968),(353,88),(7937,3968),(1409,704),(7937,3968),(7937,3968),(2729,1364)]),
 3:(5,4,[(541,540),(541,540),(331,30),(331,30)]),
 5:(4,1,[(101,100)]),
 7:(4,2,[(197,196),(3137,784)]),
 11:(3,1,[(3631,605)]),
 13:(3,1,[(35153,4394)]),
 8191:(1,1,[(573371,573370)])}
def compute():
    summary=[]
    for p,(A,L,rows) in panel.items():
        ask(len(rows)==L,p)
        for i,(q,d) in enumerate(rows):
            ask(0<d and pow(2,d,q)==1,q)
            ask(pow(p,A+i+L,d)==pow(p,A+i,d),p)
            z=pow(2,pow(p,A+i,d),q)
            summary.append(dict(p=p,A=A,L=L,i=i,q=q,d=d,z=z))
    return summary

def build():
    summary=compute()
    keep('panels.json',json.dumps(summary,indent=1))
    keep('Hardest.lean',seal(intro('NoRoot')+declaration(573371,563303)))
    wrote=set()
    for p in panel:
        text=intro('Repeated' if p!=8191 else 'Repeated\nimport Hardest')
        text+='set_option exponentiation.threshold 600000\n\n'
        A,L,rows=panel[p]
        for r in summary:
            if r['p']!=p:continue
            q,z,d,i=r['q'],r['z'],r['d'],r['i']
            if q not in wrote:
                text+=f'theorem prime{q} : Nat.Prime {q} := by norm_num\n\n'
                wrote.add(q)
            if p!=8191 and (q,z) not in wrote:
                text+=declaration(q,z)+'\n'
                wrote.add((q,z))
            name=f'reject{q}_{z}'
            text+=(f'theorem line{p}_{i} (n m : ℕ) : ways n 16 ≠ 2^({p}^({A}+{i}+{L}*m)) := by\n'
              +f'  exact misses (p:={p}) (i:={A}+{i}) (L:={L}) {q} {d} {z} {name}\n'
              +f'    prime{q} {name}_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) m n\n\n')
        text+=f'theorem cutoff{p} (n a : ℕ) (le : {A}≤a) : ways n 16 ≠ 2^({p}^a) := by\n'
        text+=f'  have b := Nat.mod_lt (a-{A}) (by decide : 0<{L})\n'
        for i in range(L):
            if i+1<L:
                text+=f'  by_cases h{i} : (a-{A})%{L}={i}\n  · '
            else:
                text+=f'  have h{i} : (a-{A})%{L}={i} := by omega\n  '
            text+=f'rw [take_class {A} {L} {i} a le h{i}];exact line{p}_{i} n _\n'
        keep(f'Base{p}.lean',seal(text))
    print("PASS",len(summary),"exponent classes and",len(set((r['q'],r['z']) for r in summary)),"certificates")
if __name__=="__main__":build()
