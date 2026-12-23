"""Read the two transfers on common starts, using integer products and moments.
Only --record creates a receipt. No proof or original root tally supplies the answers.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json, sys
import local, parity_check, returns_check

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes/duo-check.json'
STEPS=38
PERIOD=1<<83
EV=7699581298329487665230
LABEL={(1,1):'x',(2,2):'s',(1,3):'r',(3,1):'l'}


def require(test,item):
    if not test:
        raise ArithmeticError(item)


def paths(seed):
    active={0:138}
    out=[]
    visited=0
    for t in range(1,STEPS+1):
        stage=[]
        new={}
        for prefix,a in sorted(active.items()):
            choices=''
            for i in range(4):
                j=prefix+i*4**(t-1)
                k=seed+128*j
                depth=7+t
                census=local.Census(k,160)
                # Equality of the direct moment index and integer polynomial index
                # is checked at all three disks. No formula for how many survive.
                p,l,r=returns_check.split(k,census,a,depth)
                require(p==3 and (l,r) in LABEL,(seed,j,t,a,p,l,r))
                action=LABEL[l,r]
                choices+=action
                if action in 'lr':
                    new[j]=a+((1<<depth) if action=='r' else 0)
                visited+=3
            stage.append([str(prefix),str(a),choices])
        out.append(stage)
        active=new
    return out,visited


def visit(events,j,t):
    for i,stage in enumerate(events[:t]):
        y=str(j%4**i)
        entry=next(row for row in stage if row[0]==y)
        result=entry[2][(j//4**i)%4]
        if result in 'xs':
            return result
    return 'p'


def pieces(stage,t):
    for prefix,a,choices in stage:
        for digit,v in enumerate(choices):
            yield int(prefix)+digit*4**(t-1),v


def counts(odd,even):
    rows=[]
    words=[]
    split=free=joint=0
    for t in range(1,STEPS+1):
        split*=4
        free*=4
        joint*=4
        pending=eligible=waiting=0
        fresh=[]
        for j,v in pieces(odd[t-1],t):
            if v=='s':
                split+=1
            if v in 'lr':
                pending+=1
        for j,v in pieces(even[t-1],t):
            paired=visit(odd,j,t)!='x'
            if v=='s':
                free+=1
                if paired:
                    joint+=1
                    fresh.append(j)
            if v in 'lr':
                waiting+=1
                eligible+=int(paired)
        size=4**t
        rows.append([str(n) for n in (size,split+pending,free+waiting,joint,eligible)])
        if t>=3:
            require((split*4,pending)==(size,0),'odd')
            require(12*(free+waiting)==size+32 and waiting==eligible==4,'even')
            require(4*joint+8==free+waiting and 4*(joint+eligible)==free+waiting+8,'joint')
            require(3*joint+4==4**(t-2),'divided')
            cut=2**(2*t-1)
            require(len(fresh)==(0 if t==3 else 4),'new separations')
            require(all((i+cut)%size in fresh for i in fresh),'last bit')
            words += [[7+2*t-1,str(47+128*i)] for i in fresh if i<cut]
    for j,v in pieces(even[-1],STEPS):
        if v in 'lr':
            words.append([83,str(47+128*j)])
    require(len(words)==74 and sum(w==83 for w,r in words)==4,'compression')
    for i,(w,k) in enumerate(words):
        require(0<=int(k)<1<<w,'canonical')
        require(all((int(k)-int(r))%(1<<min(w,f)) for f,r in words[:i]),'disjoint')
    return rows,words


def one_count(start,n,w,r):
    m=1<<w
    return (start+n+m-1-r)//m-(start+m-1-r)//m


def screen_count(words,start,n):
    raw=sum(one_count(start,n,w,int(r)) for w,r in words)
    return raw-one_count(start,n,74,EV-31)+one_count(start,n,77,EV-31)


def direct(odd,even,s):
    if s%128!=47:
        return False
    j=s//128
    if visit(odd,j,38)=='x' or visit(even,j,38)=='x':
        return False
    k=s+31
    return k%2**74!=EV or k%2**77==EV


def run():
    odd,op=paths(59)
    even,ep=paths(78)
    rows,words=counts(odd,even)
    for j in range(64):
        require((visit(odd,j,2)=='s')==(j%16 in (0,7,8,15)),'odd first')
        require((visit(even,j,2)=='p')==(j%16 in (0,4,11,15)),'even first')
        require((visit(odd,j,3)=='x' and visit(even,j,3)!='x')==(j%32 in (4,27)),'overlap')
    final=[]
    rejects=0
    for digit in range(8):
        k=EV+(digit<<74)
        a=138
        c=local.Census(k,180)
        old=returns_check.split(k,c,a,70)
        child=returns_check.split(k,c,a+2**70,71)
        mark=70 if old==[2,0,1] else 71 if child==[3,1,1] else 0
        require(mark or (old==[2,0,3] and child==[3,2,2]),'late split')
        for j in range(64):
            s=k-31+(j<<77)
            require(s%128==47 and visit(odd,s//128,38)==visit(even,s//128,38)=='s','overlap with first losses')
            require((mark==0)==direct(odd,even,s)==(screen_count(words,s,1)==1),'late')
            rejects+=int(mark>0)
        final.append([str(k-31),mark])
    initial=sum(1<<(83-w) for w,r in words)
    limit=1_574_122_160_956_548_404_120
    require(rejects==448 and initial-rejects==limit,'word totals')
    require(PERIOD-6144*limit==2736128,'margin')
    cases=[(0,0),(0,6064),(0,1<<20),(47,20000),(EV-32,3),(EV-31+2**74,1)]
    cases+=[(max(0,int(r)-515),1097) for w,r in words]
    intervals=[]
    for a,n in cases:
        answer=screen_count(words,a,n)
        step=sum(direct(odd,even,k) for k in range(a,a+n))
        require(step==answer,'direct interval')
        intervals.append([str(a),str(n),str(answer)])
    for a in (0,47,EV-32,EV+2**74,PERIOD-1,10**100+1):
        for n in (1,1<<19,1<<65,PERIOD,1650509502228355999000049,10**100+123):
            answer=screen_count(words,a,n)
            require(abs(PERIOD*answer-limit*n)<=76*PERIOD,'boundary')
            require(n!=PERIOD or answer==limit,'period')
            require(n<1650509502228355999000049 or 6144*answer<n,'strict')
            intervals.append([str(a),str(n),str(answer)])
    files=[Path(__file__),Path(local.__file__),Path(parity_check.__file__),
           Path(returns_check.__file__),Path(parity_check.parity.__file__)]
    return dict(scope='Joint path screen and a subsequent loss at 138. Only necessary for a full 44-run.',
        stages=STEPS,products=op+ep+48,odd=odd,even=even,
        letters=dict(x='loss',s='separation',l='left',r='right'),
        columns=['shared','oddPass','evenPass','bothDivided','pending'],rows=rows,
        words=words,late=final,removed=rejects,limit=str(limit),intervals=intervals,
        sha256={str(p.relative_to(HERE.parents[1])):sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    report=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(report,separators=(',',':'))+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes())==report,'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(report['products'],'product checks,',len(report['words']),'words,',len(report['intervals']),'intervals.')
    print(report['rows'][2],report['rows'][-1],report['limit'])
