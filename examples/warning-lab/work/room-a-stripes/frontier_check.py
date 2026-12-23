
"""Read both children directly at every visited word. Run normally to
compare with the recorded control. --probe writes nothing. --record is
exclusive. No recurrence for the number of children is used to prune.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,sys
import run_family,parity_check,run_rows

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
FILE=ROOT/'frontier-check.json'
SEEDS=ROOT/'after-check.json'
FREQ=ROOT/'frequency-verified/frequency.json'
EARLIER=ROOT/'run-paths.json'
WITNESS=26589047229808068520014


def require(test,reason):
    if not test:raise ArithmeticError(reason)


def integer_symbol(k,a,h,c):
    # Independent translated product. No evaluation of a rational sum.
    poles=parity_check.factors(a,h,c)
    reduced=parity_check.normalized(k,poles,c)
    return max(i for i,v in enumerate(reduced) if v)+1-sum(s==0 for _,s in poles)


def node(k,y,a,d,C,m):
    """Four actual input extensions, each with two actual measurements."""
    e=d+2*(m-1)
    bits=C+2*m+2
    h=d+m
    base=a+(y<<d)
    cut=max((d+1)*(d+2)//2,C+3*(m+1))
    require(bits-1<=cut<1<<d and y%2==1 and y<1<<m and k<1<<e,'scope')
    # For odd y, each coefficient 2^d/(a+2^d*y-j) is integral
    # at 2 through the cutoff. All j>=bits can be dropped.
    tabs=[run_family.factors(u,bits-1,d,bits) for u in (base,base+(1<<h))]
    results=[]
    for i in range(4):
        x=k+(i<<e)
        vals=[run_family.read(x,tab,bits) for tab in tabs]
        require(all(v%(1<<(bits-2))==0 for v in vals),'parent order')
        r=[v>>(bits-2) for v in vals]
        if all(v%2==0 for v in r):
            pair=[2,2]
            extra=[1,1]
        else:
            pair=[3 if v==0 else 1 for v in r]
            extra=[2 if v==0 else 1 if v==2 else 0 for v in r]
        mark={(1,1):'lost',(2,2):'divided',(3,1):'left',(1,3):'right'}[tuple(pair)]
        # An independent product test of every represented allowance.
        require(integer_symbol(x,base,h,C+3*m)==3,('parent',x,base,h))
        for u,v in enumerate(pair):
            actual=integer_symbol(x,base+(u<<h),h+1,C+3*m+1+extra[u])
            require(actual==v,('child',x,base,h,u,actual,v))
        results.append([x,r,mark])
        parity_check.binomial.cache_clear()
    return results


def follow(seed,a,d,p,steps,table,counters,classes):
    live=[(seed,1)]
    C=2*d-p-1
    trace=[]
    lost=divided=0
    for m in range(1,steps+1):
        current=[]
        new=[]
        h=d+m
        width=d+2*m
        lost*=4
        divided*=4
        for k,y in live:
            addr=a+(y<<d)
            choices=node(k,y,a,d,C,m)
            counters['quarters']+=1
            outcomes=Counter(s for x,r,s in choices)
            require(outcomes in [dict(lost=2,divided=2),dict(lost=2,left=1,right=1)],'route')
            current.append([k,addr,[[r,mark] for x,r,mark in choices]])
            for x,_,mark in choices:
                if mark=='lost':
                    lost+=1
                    if h<=table['through']:
                        require(any((A,D)==(addr,h) and w<=width and x%(1<<w)==z
                                    for z,w,A,D in table['losses']),('older class',x,addr,h))
                        counters['older']+=1
                elif mark=='divided':divided+=1
                else:new.append((x,y+((1<<m) if mark=='right' else 0)))
                if mark in ('lost','divided'):classes.append((x,width,a,addr,h,mark))
        live=sorted(new)
        require(lost+divided+len(live)==4**m,'unaccounted extensions')
        trace.append(dict(lost=lost,divided=divided,live=[[x,a+(y<<d)] for x,y in live],
                          rows=current if a==10 else []))
        if not live:break
    return trace


def run():
    table=json.loads(FREQ.read_bytes())
    seeds=json.loads(SEEDS.read_bytes())['records']
    counters=Counter()
    classes=[]
    allrows=[]
    for entry in seeds:
        a,d,p=map(entry.get,['address','depth','p'])
        x,z=[pair[0] for pair in entry['pairs'][0]]
        require((x+z)%(1<<d)==a-1,'reflection')
        # Match the frozen table through depth 71 subject to the proven
        # budget. Test 8 rounds for parent depths above 63.
        steps=min((2**d-1-(2*d-p-1))//3-1,max(8,table['through']-d))
        traces=[follow(q,a,d,p,steps,table,counters,classes) for q in [x,z]]
        def summary(t,code):
            part=code[min(t,len(code))-1]
            return part['lost']*4**max(t-len(code),0),len(part['live'])
        for t in range(2,steps+1):
            (u,v),(w,b)=[summary(t,q) for q in traces]
            scale=4**t
            if entry['failures']:
                require(v+b==4 and 3*(u+w)+8==5*scale,'joint count')
                for n,r in [(u,v),(w,b)]:
                    require((r==0 and n*4==scale*3) or
                            (r==4 and 12*n+32==11*scale),'sided count')
            else:require(v+b==0 and u==w==scale//2,'stopping count')
            counters['horizons']+=1
        limits=[summary(steps,q) for q in traces]
        allrows.append(dict(a=a,d=d,p=p,steps=steps,first=[x,z],lost=[n for n,r in limits],
          still=[q[-1]['live'] for q in traces],depths=[len(q) for q in traces],
          detail=traces if a==10 else None))
    old=json.loads(EARLIER.read_bytes())['records']
    depth=Counter()
    for k,a,paid,path in old:
        options=[(t,h,s) for x,e,b,t,h,s in classes if b==a and k%(1<<e)==x]
        require(options==[(*path[-1][:2],'lost' if paid else 'divided')],('original',k))
        if paid:depth[path[-1][1]]+=1
    require(depth=={8:16,9:8,10:3,13:1},'original depth profile')
    require([(h,s) for x,e,b,t,h,s in classes if b==10 and WITNESS%(1<<e)==x]
            ==[(13,'divided')],'collision with first path')
    require([WITNESS,75,138,70] in table['losses'],'missing return')
    late=[integer_symbol(WITNESS,x,h,c) for x,h,c in
          [(138,70,142),(138,71,142),(138+(1<<70),71,143)]]
    require(late==[2,0,1],'return')
    n=next(row for row in allrows if row['a']==10)['lost'][0]
    require(12*(n+256)-11*4**38==3040,'strict lower bound')
    files=[HERE,Path(run_family.__file__),Path(run_rows.__file__),Path(parity_check.__file__),
           Path(parity_check.parity.__file__),
           SEEDS,FREQ,EARLIER]
    return dict(scope='Direct extension tests until both degrees split or are lost, up to steps. Arithmetic controls, no extrapolation.',
      quarters=counters['quarters'],allowances=counters['quarters']*4,
      products=counters['quarters']*12+3,earlier=counters['older'],
      jointChecks=counters['horizons'],original=len(old),depth={str(k):v for k,v in sorted(depth.items())},
      late=dict(allowance=WITNESS,width=75,firstEnd=13,lossDepth=70,indices=late,certified78=n+256),
      addresses=allrows,sha256={str(p.relative_to(HERE.parents[2])):sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    result=run()
    if sys.argv[1:]==['--record']:
        with FILE.open('x') as f:f.write(json.dumps(result,separators=(',',':'))+'\n')
    elif sys.argv[1:]==[]:require(result==json.loads(FILE.read_bytes()),'changed report')
    else:require(sys.argv[1:]==['--probe'],'arguments')
    print({k:v for k,v in result.items() if k not in ('addresses','sha256')})
    print('Surviving extensions by address and transfer word')
    print([(q['a'],q['steps'],list(map(len,q['still']))) for q in result['addresses']])
