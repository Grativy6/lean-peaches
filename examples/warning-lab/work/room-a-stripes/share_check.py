"""Construct disjoint sufficient classes for the 83-bit count, checking
both children at every transfer. A separate reconstruction from Lean.
No flag compares the recorded result. --probe is read-only, --record
creates a new file exclusively. All counts use [0, X).
"""
from pathlib import Path
from collections import Counter
from hashlib import sha256
from fractions import Fraction
from bisect import bisect_left
import json,sys
import frontier_check as fc
import side_rows,returns_check,run_family

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=ROOT/'share-check.json'
WIDTH=83
PERIOD=1<<WIDTH
MASS=598566371486443418719064
B=61890312227474923184
D=10**21
STEPS={10:38,18:35,26:33,98:14,50:1,58:1,66:1,114:1}
OVERLAP=1082027908414798


def require(test,reason):
    if not test:raise ArithmeticError(reason)


def load(name):
    return json.loads((ROOT/(name+'.json')).read_bytes())


def follow(seed):
    a,d,e=seed['address'],seed['depth'],seed['width']
    base,p=seed['base'],seed['p']
    group=str(base%32) if a==10 else 'runs'
    require(seed==run_family.classify(seed['n'],p,seed['parity']),'seed changed')
    require(d==e+2 and seed['transfer'] is not None,'transfer')
    result=[[base+(i<<e),d,a,d,group] for i,val in enumerate(seed['readings']) if val]
    require(len(result)==3,'direct')
    live=[(seed['transfer'],1)]
    for m in range(1,STEPS[a]+1):
        continuing=[]
        for x,y in live:
            for k,_,mark in fc.node(x,y,a,d,2*d-p-1,m):
                if mark=='lost':
                    result.append([k,d+2*m,a+(y<<d),d+m,group])
                elif mark in ('left','right'):
                    continuing.append((k,y+((1<<m) if mark=='right' else 0)))
                else:require(mark=='divided','unread verdict')
        live=continuing
        if not live:break
    return result


def assemble():
    rows=[]
    seeds=[q for q in load('run-family')['data'] if q['address'] in STEPS]
    require(Counter(q['address'] for q in seeds)=={a:2 for a in STEPS},'seeds')
    for seed in seeds:rows.extend(follow(seed))
    for side in load('returns-replay')['sides']:
        b=side['parity']
        require(side==returns_check.check_side(b),'late words changed')
        d=side['depth']
        for choice in side['choices']:
            if choice['mark']=='divided':continue
            after=int(choice['mark']=='next')
            rows.append([choice['k'],side['width']+3,138+(after<<d),d+after,'27' if b else '14'])
    small=side_rows.prepare()
    require(small==load('side-rows')['rows'],'short products')
    rows.extend([x,e,a,d,'cells'] for x,e,a,d,*_ in small)
    return sorted(rows,key=lambda z:(z[1],z[0]))


def interval(row,width):
    x,e=row[:2]
    require(0<=x<1<<e and 5<=e<=width,'word')
    j=int(f'{x:0{e}b}'[::-1],2)
    return j<<(width-e),(j+1)<<(width-e)


def union(words,width=WIDTH):
    edges=sorted(interval(w,width) for w in words)
    end=total=0
    for lo,hi in edges:
        total+=max(0,hi-max(lo,end))
        end=max(end,hi)
    return total


def count(rows,X):
    return sum((X+(1<<e)-1-x)>>e for x,e,*_ in rows)


def matches(rows,k):
    return [row for row in rows if k%(1<<row[1])==row[0]]


def compare(rows):
    found=[]
    census=[list(map(int,line.split()[:2])) for line in (ROOT/'counts.txt').read_text().splitlines()]
    lost=[list(map(int,line.split()[:4])) for line in (ROOT/'losses.txt').read_text().splitlines()]
    require([k for k,_ in census]==list(range(2,2049)),'scope')
    for k,n in census:
        hit=matches(rows,k)
        require(k-n==2*len(hit),('deficit',k,n,hit))
        if hit:found.append([k,*hit[0][2:4],2])
    require(sorted(found)==sorted(lost) and len(found)==127,'site')
    require(count(rows,2049)==127 and count(rows,PERIOD)==MASS,'boundaries')
    earlier=load('frequency-verified/frequency')
    older=earlier['losses']
    w=max(WIDTH,max(t[1] for t in older))
    joint=union(rows+older,w)
    before=union(older,w)
    require(Fraction(before,1<<w)==Fraction(earlier['any']),'previous union')
    require([OVERLAP,52,99,54] in older and matches(rows,OVERLAP)==[[334,9,138,8,'14']],'double')
    missed=min(w for w in older if not matches(rows,w[0]))
    controls=[]
    for k,e,a,q in [missed,[OVERLAP,9,138,8],[OVERLAP,52,99,54]]:
        c=returns_check.local.Census(k,220)
        tags=returns_check.split(k,c,a,q)
        degrees=[c.degree(z,h)[0] for z,h in [(a,q),(a,q+1),(a+(1<<q),q+1)]]
        require(degrees[0]-sum(degrees[1:])==2 and tags[0]+1-sum(tags[1:])==2,'witness')
        controls.append([k,a,q,degrees])
    return dict(through=2048,found=len(found),sites=dict(sorted(Counter(str(a) for _,a,_,_ in found).items())),
                comparisonBits=w,before=before,onlyOld=joint-(MASS<<(w-WIDTH)),onlyNew=joint-before,
                overlap=OVERLAP,controls=controls)


def maximum(rows,b,d):
    """Maximise b*X - d*count(X) exactly on 0 <= X < 2^83.
    With j low bits fixed, every later comparison needs only the rank
    of those bits among the surviving residues mod 2^j. Ties in score
    retain the largest suffix. A high prefix may be fixed afterwards.
    """
    steps=[]
    slope=b*PERIOD
    for j in range(1,WIDTH+1):
        now=sorted(x for x,e,*_ in rows if e==j)
        later=sorted({x%(1<<j) for x,e,*_ in rows if e>j})
        coeff,rem=divmod(slope<<(j-1),PERIOD)
        require(rem==0,'nonintegral increment')
        steps.append((j,coeff,now,later))
        slope-=len(now)*d*(1<<(WIDTH-j))
    require(slope==b*PERIOD-d*MASS,'period increment')

    def advance(states,j,bits):
        _,coeff,now,later=steps[j-1]
        new={}
        for score,x in states.values():
            for bit in bits:
                y=x+(bit<<(j-1))
                t=score+bit*coeff-d*bisect_left(now,y)
                rank=bisect_left(later,y)
                new[rank]=max(new.get(rank,(t,y)),(t,y))
        return new

    levels=[{0:(0,0)}]
    for j in range(1,WIDTH+1):
        levels.append(advance(levels[-1],j,(0,1)))
    best,x=levels[-1][0]
    require(best==b*x-d*count(rows,x),'maximum witness')
    result=dict(maximum=best,at=x,states=sum(map(len,levels)))
    if slope<0:
        periods=best//(-slope)
        high=0
        for j in range(WIDTH,0,-1):
            trial=high+(1<<(j-1))
            states=levels[j-1]
            for h in range(j,WIDTH+1):
                states=advance(states,h,((trial>>(h-1))&1,))
            if states[0][0]+periods*slope>=0:high=trial
        last=periods*PERIOD+high
        require(b*last>=d*count(rows,last) and b*(last+1)<d*count(rows,last+1),'last failure')
        result.update(last=last,guaranteedFrom=last+1,atLast=count(rows,last))
    return result


def audit():
    rows=assemble()
    groups=Counter()
    for x,e,a,q,g in rows:
        require(a<1<<q and ((x%32 in [14,27])==(g in ['14','27'])),'shape')
        groups[g]+=1<<(WIDTH-e)
    require(groups['14']==295934966259831100058728 and groups['27']==283341988972178712823552,
            ('stripes',groups))
    require(groups['cells']==load('side-rows')['cover'] and sum(groups.values())==union(rows)==MASS,
            ('double count',groups))
    require(B*PERIOD<D*MASS<(B+1)*PERIOD,'rounding')
    check=compare(rows)
    discrepancy=maximum(rows,MASS,PERIOD)
    decimal=maximum(rows,B,D)
    require(decimal['guaranteedFrom']<1<<149,'threshold')
    files=[HERE/n for n in ['share_check.py','side_rows.py','frontier_check.py','local.py',
                            'parity_check.py','parity.py','run_family.py','run_rows.py','returns_check.py']]
    files.extend(ROOT/n for n in ['side-rows.json','returns-replay.json','run-family.json',
                                  'frequency-verified/frequency.json','counts.txt','losses.txt'])
    return dict(scope='Separate integer reconstruction of a sufficient event. No negative test for loss.',
        width=WIDTH,period=PERIOD,covered=MASS,groups=dict(groups),entries=len(rows),census=check,
        discrepancy=discrepancy,decimal=decimal,columns=['residue','bits','address','depth','group'],
        words=rows,sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    data=audit()
    require(json.loads(json.dumps(data))==data,'format')
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(data,separators=(',',':'))+'\n')
    elif not sys.argv[1:]:require(json.loads(OUT.read_bytes())==data,'record changed')
    else:require(sys.argv[1:]==['--probe'],'usage')
    print({k:v for k,v in data.items() if k not in ['words','sha256']})
