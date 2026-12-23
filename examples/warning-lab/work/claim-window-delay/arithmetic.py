"""Independent reconstruction from integer polynomials, counts and small residues."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd, isqrt, lcm
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
CASES=[(1,8),(2,7),(3,5),(5,9),(7,13),(9,17),(11,21),(13,25),
       (15,29),(16,33),(17,33),(19,37),(21,41),(23,45),(46,10)]
THREE=(19,37,67)
PANELS=[THREE,(19,37,61),(19,29,67),(19,41,67),(19,59,67)]
FULL=[19,29,37,41,43,53,59,61,67,73,79,103,107,113,131,139,181,269]

def need(value,message):
    if not value:raise ValueError(message)

def z(x):
    v=abs(x)
    return (v&-v).bit_length()-1

def legal(k,n):
    return sum(comb(n,j) for j in range(min(n,k)+1))

def start(k):
    # Assemble in the falling factorial basis, clearing k! only once.
    whole=[0]*(k+1)
    f=[1]
    for j in range(k+1):
        unit=factorial(k)//factorial(j)
        for i,a in enumerate(f):whole[i]+=a*unit
        f=[x-j*y for x,y in zip([0]+f,f+[0])]
    return whole

def transform(xs,side):
    # Q(2X) or Q(1+2X) via repeated synthetic division.
    ys=xs.copy()
    if side:
        for t in range(len(xs)-1):
            for i in range(len(xs)-1,t,-1):
                ys[i-1]+=ys[i]
    return [x<<i for i,x in enumerate(ys)]

def degree(xs):
    return -min((z(x),-i) for i,x in enumerate(xs) if x)[1]

def csv(xs):return ','.join(map(str,xs))

def trace(k,L):
    lines=[f"case {k} {L}"]
    candidates=[];levels=[]
    live={0:start(k)}
    need(degree(live[0])==k,"degree at zero")
    for d in range(L):
        q=1<<d
        nxt={}
        layer=[]
        for r,P in sorted(live.items()):
            e=degree(P)
            initial=legal(k,r)
            need(factorial(k)*initial==P[0],"scaling")
            need(factorial(k)*legal(k,r+q)==sum(P),"step")
            delta=next((j for j in range(1,k+1) if z(legal(k,r+j*q))!=z(initial)),0)
            need(delta<=e,(k,d,r,"late",delta,e))
            layer.append([r,e,delta])
            if r+q>2*k+1:candidates.append(r+q)
            child=0
            for bit in (0,1):
                A=transform(P,bit)
                if (sz:=degree(A)):
                    nxt[r+bit*q]=A;child+=sz
                else:
                    a=r+bit*q
                    need(all(z(legal(k,a+2*q*t))==z(legal(k,a)) for t in (1,2,7)),(k,d,a))
            need(child<=e,"split")
        levels.append(layer)
        need(sum(x[1] for x in layer)<=k,"budget")
        lines.append(f"depth {d} "+' '.join(csv(t) for t in layer))
        live=nxt
    need(candidates==sorted(set(candidates)),"repetition")
    need(len(candidates)<=k*max(0,L-k.bit_length()),"quadratic price")
    lines.append("plan "+csv(candidates))
    hits=[2*k+1] if 2*k+1<1<<L else []
    picked=candidates
    if k>=3 and k%2==1:
        M=lcm(*range(1,k+1))*(4 if (k+1)&k==0 else 1)
        picked=[n for n in candidates if M%(n+1)==0]
        lines.append("possible "+csv(picked))
    for n in picked:
        if legal(k,n).bit_count()==1:hits.append(n)
    if k>=3 and k%2==1:lines.append("hits "+csv(hits))
    limit=min(1<<L,1<<13)
    direct=[n for n in range(k+1,limit) if legal(k,n).bit_count()==1]
    need(direct==[n for n in hits if n<limit],"direct scan")
    return dict(k=k,L=L,levels=levels,candidates=candidates,picked=picked,hits=hits,
                direct=max(0,limit-k-1)),lines

def period(m):
    need(gcd(m,factorial(17))==1,m)
    current=1
    for j in range(1,m+1):
        current=(2*current)%m
        if current==1%m:return j
    raise ValueError(m)

def conflict(n,x,y):
    return n%x<=17 and n%y<=17 and (n%x-n%y)%gcd(period(x),period(y))!=0

def rejects(n,panel):
    return any(conflict(n,x,y) for x,y in combinations(panel,2))

def panels(rows):
    # Any successful trio on 38,47,142 uses at least two moduli <=38.
    # A modulus >142 can be replaced by 1 on those three tests.
    valid=[p for p in range(1,143) if gcd(p,factorial(17))==1]
    triples=[p for p in combinations_with_replacement(valid,3) if p[1]<=38]
    passed=[p for p in triples if all(rejects(n,p) for n in [38,47,142])]
    need(passed==[THREE],"not unique")
    need(all(rejects(n,THREE) for n in rows),"miss")
    for pair in combinations_with_replacement(rows,2):
        need(any(all(rejects(n,p) for n in pair) for p in PANELS[1:]),pair)
    M=lcm(*range(1,18))
    factors=[a for t in range(1,isqrt(M)+1) if M%t==0 for a in (t,M//t)]
    tests=sorted(f-1 for f in factors if f>36)
    need(len(set(factors))==len(factors)==480 and len(tests)==451,"price")
    need(all(rejects(n,FULL) for n in tests),"factor test")
    print("PASS",len(triples),"ordered-by-size panels, all 231 row pairs with replacement and",len(tests),"later factor rows")
    return dict(rows=rows,tests=tests,menu=valid,panels=list(map(list,PANELS)),full=FULL,
                periods={str(p):period(p) for p in sorted(set(valid+FULL))})

def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--lean',type=Path,help="stdout from lean --run Emit.lean")
    cli.add_argument('--save',type=Path,help="write a new record")
    args=cli.parse_args()
    data=[];sections=[]
    for k,L in CASES:
        record,part=trace(k,L)
        data.append(record);sections.extend(part)
        print(k,L,len(record['candidates']),len(record['picked']),record["hits"])
    seventeen=next(c for c in data if c["k"]==17)
    need(len(seventeen["candidates"])==474 and len(seventeen["picked"])==21,"17")
    clocks=panels(seventeen["picked"])
    sections+=["final ","independent "]
    stream=('\n'.join(sections)+'\n').encode('ascii')
    if args.lean:need(stream==args.lean.read_bytes(),"Lean transcript mismatch")
    digest=sha256(stream).hexdigest()
    print("PASS",len(data),"cases,",sum(c['direct'] for c in data),"direct rows,",
          sum(len(l) for c in data for l in c["levels"]),"degree and delay triples")
    print("Stream SHA256",digest)
    if args.lean:print("PASS matched the Lean output byte for byte")
    info={"cases":data,"clocks":clocks,"digest":digest}
    if args.save:
        with args.save.open('x') as out:json.dump(info,out,separators=(',',':'));out.write('\n')
    if (ROOT/'survey.json').exists():need(info==json.loads((ROOT/'survey.json').read_bytes()),"record mismatch")

if __name__=="__main__":main()
