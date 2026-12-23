"""Generate witness data for the 24-swap boundary. Lean checks all large-row exclusions.
Only Python's standard library is used. Existing files are compared, never replaced.
"""
import math
from pathlib import Path
from itertools import product
import argparse,json

HERE=Path(__file__).resolve().parent
K=24
MODS=[2**17-1,2**19-1,2**13-1,29]
A=math.prod(MODS[:3])
B=29*A
X=[0,1]

def need(cond,*details):
    if not cond:raise ValueError(details)

def trim(a):
    while a and not a[-1]:a.pop()
    return a

def add(p,a,b):
    c=a+[0]*max(0,len(b)-len(a))
    for i,x in enumerate(b):c[i]=(c[i]+x)%p
    return trim(c)

def neg(p,a):
    return [(-x)%p for x in a]

def mul(p,a,b):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return trim([x%p for x in c])

def divide(p,a,b):
    r=a.copy()
    q=[0]*max(0,len(a)+1-len(b))
    while len(r)>=len(b):
        i=len(r)-len(b)
        q[i]=r[-1]*pow(b[-1],-1,p)%p
        for j,v in enumerate(b):r[i+j]=(r[i+j]-q[i]*v)%p
        trim(r)
    need(add(p,mul(p,q,b),r)==a,'division')
    return trim(q),r

def bezout(p,A,B):
    a,b=[1],[]
    c,d=[],[1]
    while B:
        q,r=divide(p,A,B)
        A,B=B,r
        a,b=b,add(p,a,neg(p,mul(p,q,b)))
        c,d=d,add(p,c,neg(p,mul(p,q,d)))
    i=[pow(A[-1],-1,p)]
    return mul(p,A,i),mul(p,a,i),mul(p,c,i)

def count(n):
    return sum(math.comb(n,j) for j in range(K+1))

def polynomial(p,target):
    f=[1]
    h=[1]
    for j in range(K):
        f=mul(p,f,[-j,1])
        h=add(p,mul(p,[j+1],h),f)
    return add(p,h,[-target*math.factorial(K)])

def rootsets(p):
    # Separate calculation of every attainable residue for each small row.
    nums=[1]*(K+1)
    out=[[],[]]
    for r in range(p):
        if nums[K] in (1,2):out[nums[K]-1].append(r)
        for j in range(K,0,-1):nums[j]=(nums[j]+nums[j-1])%p
    return out

def proof(p,target,roots):
    f=polynomial(p,target)
    t,w=1,[1]
    steps=[]
    while t<=p:
        q,w=divide(p,mul(p,X,mul(p,w,w)),f)
        steps.append((q,w))
        t*=2
    need(t-1==p,'mask')
    g,u,v=bezout(p,f,add(p,w,neg(p,X)))
    z=[1]
    for r in roots:z=mul(p,z,[-r,1])
    need(g==z,'roots')
    return u,v,steps

def code(a):return '['+','.join(map(str,a))+']'

def zmul(a,b):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return trim(c)
def zplus(a,b):
    c=a+[0]*max(0,len(b)-len(a))
    for i,x in enumerate(b):c[i]+=x
    return trim(c)
def exactF(target):
    f=[1];a=[1]
    for j in range(K):
        f=zmul(f,[-j,1])
        a=zplus(zmul([j+1],a),f)
    return zplus(a,[-math.factorial(K)*target])
def diff(p,a,b):
    terms=zplus(a,[-x for x in b])
    need(all(x%p==0 for x in terms),'coefficient difference')
    return code([x//p for x in terms])
def certificate(p,t,roots):
    u,v,steps=proof(p,t,roots)
    suf=str(p)+'x'+str(t)
    f=exactF(t)
    w=[1];lines=[]
    for a,b in steps:
        carry=diff(p,[0]+zmul(w,w),zplus(zmul(a,f),b))
        lines.append('('+code(a)+','+code(b)+','+carry+')')
        w=b
    g=[1]
    for r in roots:g=zmul(g,[-r,1])
    correction=diff(p,zplus(zmul(u,f),zmul(v,zplus(w,[0,-1]))),g)
    terms=',\n  '.join(lines)
    return f"""import AllResidues
namespace Window.Growing
open Window.K
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def entries{suf} : List ℕ := {code(roots)}

def proof{suf} : Moves := [
  {terms}]

theorem rows{suf} {{n : ℕ}} (h : ways n 24 ≡ {t} [MOD {p}]) :
    ∃ r∈entries{suf}, n ≡ r [MOD {p}] := by
  let proofPrime : Fact (Nat.Prime {p}) := ⟨by norm_num⟩
  apply all_residues (U:={code(u)}) (V:={code(v)}) (E:={correction}) (ms:=proof{suf}) _ h
  decide +kernel

end Window.Growing
"""

def endings(d):
    ns=list(range(16))
    for i in range(d):
        ns=[n for r in ns for n in (r,r+2**(i+4)) if count(n)%2**(i+1)==0]
    return ns
def lowfile():
    return f"""import LowList
namespace Window.Growing
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

def low3 : List ℕ := {code(endings(3))}
def low92 : List ℕ := {code(endings(92))}

theorem at_three_bits : endings 24 3=low3 := by decide +kernel
theorem at_ninety_two : endings 24 92=low92 := by decide +kernel

end Window.Growing
"""

cases=[('A',4199,3,130,3,'three','fail_old'),('B',4200,3,128,0,'three','fail_new'),('C',4200,4,124,92,'four','fail_four')]

def target(b):
    lo,hi=0,1<<190
    while lo+1<hi:
        mid=(lo+hi)//2
        if count(mid)>1<<b:hi=mid
        else:lo=mid
    need(count(hi-1)<=1<<b<count(hi),'threshold')
    return hi

def getcase(roots,c):
    name,b,num,W,bad,mname,fail=c
    factors=MODS[:num]
    M=math.prod(factors)
    tables=[roots[p][pow(2,b,p)-1] for p in factors]
    weights=[M//p*pow(M//p,-1,p) for p in factors]
    residues=sorted({sum(i*j for i,j in zip(weights,rs))%M for rs in product(*tables)})
    need(len(residues)==math.prod(map(len,tables)),'residue count')
    for a in residues:need((count(a)-(1<<b))%M==0,'odd representative')
    x=target(b)
    q=16;low=list(range(16))
    answers=[]
    for d in range(W+2):
        inv=pow(M,-1,q)
        guesses=[x+(r-x+((u-r)*inv%q)*M)%(M*q) for r in residues for u in low]
        n=min(guesses)
        v=count(n);delta=v-(1<<b)
        need(delta>0 and delta%(M<<d)==0,'lift',d)
        limit=b-delta.bit_length()
        need(d>W or limit+d>=W,name,d,limit)
        answers.append([str(n),limit,(delta&-delta).bit_length()-1,len(guesses)])
        low=[j for r in low for j in [r,r+q] if count(j)%(1<<(d+1))==0]
        q*=2
    need(answers[bad][1]+bad==W,'tight',name)
    need(min(d+row[1] for d,row in enumerate(answers))==W,'limit',name)
    return dict(label=name,b=b,num=num,width=W,bad=bad,rows=answers,bottom=str(x),addresses=len(residues))

def lowerfile(c,obj):
    name,b,num,W,bad,mname,fail=c
    rows=obj['rows'][:W+1]
    block=',\n  '.join(z[0] for z in rows)
    return f"""import BySplit
namespace Window.Growing
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

def witnesses{name} : List ℕ := [
  {block}]

theorem works{name} : allSplits {mname} {b} {W} witnesses{name}=true := by
  decide +kernel

theorem boundary{name} (W : ℕ) : Covers 24 {mname} {b} W ↔ W≤{W} :=
  exact_budget (all_under (by decide) works{name}) (by decide) {fail} W

end Window.Growing
"""

def fails(c,obj):
    w=c[3]
    return [d for d,(_,l,*_) in enumerate(obj["rows"]) if d+l<=w]

def allendings(plots):
    needed=sorted(set(d for c,obj in zip(cases,plots) for d in fails(c,obj) if d>0))
    out="""import CheckSplits

namespace Window.Growing
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

theorem level3 : endings 24 3=low3 := at_three_bits
theorem level92 : endings 24 92=low92 := at_ninety_two
"""
    for i,d in enumerate(needed):
        if d in (3,92):continue
        before=needed[i-1]
        out+=f"""
def low{d} : List ℕ := {code(endings(d))}

theorem level{d} : endings 24 {d}=low{d} :=
  (extend_list {before} {d-before} low{before} level{before}).trans (by decide +kernel)
"""
    return out+'\nend Window.Growing\n'

def boundary(c,obj):
    name,b,num,W,bad,m,proof0=c
    M=A if num==3 else B
    target=W+1
    rule={'A':'old_places','B':'new_places','C':'add_places'}[name]
    table={'A':'oldTable','B':'newTable','C':'plus29'}[name]
    missed=fails(c,obj)
    out=f"""import DeepEndings
namespace Window.Growing
open Window.Meters
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5400

def misses{name} : List ℕ := {code(missed)}

theorem rest{name} : attempts {m} {b} {target} (witnesses{name} ++ [{obj['rows'][-1][0]}]) misses{name}=true := by
  decide +kernel
"""
    names=[]
    for d in missed:
        if d==bad:
            names.append(proof0)
            continue
        last=obj["rows"][d][0]
        q=1<<(4+d)
        u=q*pow(q,-1,M)
        v=M*pow(M,-1,q)
        lower='startA' if name=='A' else 'startB'
        ident=f"skip{name}{d}"
        names.append(ident)
        out+=f"""
theorem {ident} (n : ℕ) : ¬Echo 24 (2^{d}*{m}) ({target}-{d}) n {b} :=
  impossible (u:={u}) (v:={v}) (first:={lower}) (last:={last})
    {m}_odd (by decide) {rule} level{d} (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n
"""
    cases1='|'.join('rfl' for _ in missed)
    proofs='\n'.join('  · exact '+x for x in names)
    out+=f"""
theorem every{name} (d : ℕ) (le : d≤{target}) :
    (∃ n, Echo 24 (2^d*{m}) ({target}-d) n {b}) ↔ d∉misses{name} := by
  apply verified (by decide) rest{name} _ d le
  intro i mem
  simp only [misses{name},List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with {cases1}
{proofs}

end Window.Growing
"""
    return out

def allplots():
    roots={p:rootsets(p) for p in MODS}
    return roots,[getcase(roots,c) for c in cases]

def compare(name,s):
    need((HERE/(name+'.lean')).read_text().strip()==s.strip(),'generated Lean data differs',name)

def run():
    roots,plots=allplots()
    for p in MODS[:3]:
        for t in (1,2):
            compare(f'Odd{p}x{t}',certificate(p,t,roots[p][t-1]))
    compare('LowNumbers',lowfile())
    compare('DeepEndings',allendings(plots))
    total=0;loss=0
    for c,o in zip(cases,plots):
        key=o['label']
        compare('Boundary'+key,lowerfile(c,o))
        compare('Last'+key,boundary(c,o))
        invalid=fails(c,o)
        print(key,'exponent',o['b'],'guarantee',o['width'],'blocked at one more',invalid)
        total+=len(o['rows']);loss+=len(invalid)
        # Check all proposed first representatives again by Pascal products.
        for d,(row,L,trials,pairs) in enumerate(o['rows']):
            n=int(row);a=1;s=1
            for i in range(1,25):
                a=a*(n+1-i)//i
                s+=a
            hit=s-(1<<o['b'])
            need(s==count(n) and hit>0 and s.bit_length()==o['b']+1,key,d)
            need(s%(1<<d)==0 and s%(1<<(trials+1))==1<<trials,key,d)
            for p in MODS[:o['num']]:
                need(s%p==pow(2,o['b'],p),key,d,p)
            need(o['b']-hit.bit_length()==L,key,d)
            need((s>>(o['b']-(o['width']+1-d))==1<<(o['width']+1-d))==(d not in invalid),'top',d)
    need(total==388 and loss==17,'split count')
    need([(d,plots[2]['rows'][d][1]+d>=125) for d in range(91,97)]==
         [(91,True),(92,False),(93,True),(94,False),(95,False),(96,True)],'close neighbors')
    for b in range(28):
        reachable=pow(2,b,29) in {count(i)%29 for i in range(29)}
        need(reachable==(b<=24),'residue',b)
    # Check the two handoff examples against the exact divisibility conditions.
    for n,b,left,right in [
        (456109440139776983982819608372378274937271173518458896,4199,84,42),
        (469474466890083391137190365819361898328947884708331536,4200,74,43)]:
        v=count(n)
        need(v.bit_length()==b+1 and v>(1<<b),'length')
        need(b+1-(v^(1<<b)).bit_length()==left and (v&-v).bit_length()-1==right,'near-end')
        need((v-(1<<b))%A==0 and ((v-(1<<b))%29==0)==(b==4200),'masks')
        print('control',b,left,right,'remainder mod 29',v%29,'target',pow(2,b,29))
    print('PASS',total,'splits,',loss,'impossible and',total-loss,'with witnesses')
    return (json.dumps(plots,separators=(',',':'))+'\n').encode()

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true',help='Create the display file once')
    args=cli.parse_args()
    raw=run()
    targetfile=HERE/'cells.json'
    if args.write:
        with targetfile.open('xb') as f:f.write(raw)
    need(raw==targetfile.read_bytes(),'display data')
    print('PASS cells.json and all generated Lean witness files')
