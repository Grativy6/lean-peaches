"""Reconstruct both late input words from the first moment alone,
then compare the predicted depths and child outcomes by integer products.
Run without flags to compare with the saved record, --probe to try it
without a file, --record to create it, or --one k to classify an input.
"""
from hashlib import sha256
from math import comb,lcm
from pathlib import Path
import sys,json
import local,parity_check

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
OLD=ROOT/'frequency-verified/frequency.json'
OUT=ROOT/'returns-replay.json'
A=138
P=3
Q=lcm(*range(1,A+1))
WEIGHTS=[(-2)**j*(Q//(A-j)) for j in range(A)]
QUADRATIC=[n*(Q//(A-j)) for j,n in enumerate(WEIGHTS)]
EV=7699581298329487665230
OD=1745151667409802762299
EVEN_SPLIT=EV
ODD_SPLIT=30079350564627674044475
EARLY={8:[(x,9) for x in [187,206,315,334]],
       9:[(571,10),(1102,11),(1614,11)],10:[(78,13),(6222,13)],
       11:[(10318,15),(18510,15)],12:[(26702,17),(59470,17)],13:[(125006,18)]}


def require(test,msg):
    if not test:raise ArithmeticError(msg)


def v(x):
    if not x:raise ArithmeticError('zero order')
    return (x&-x).bit_length()-1


def estimate(k,coeff,degree):
    # For j>138, j-i*v(138-j) is at least 92 (i=1) or 45 (i=2),
    # by 3 floor(log2 j) <= j+2. Cap before any omitted term matters.
    cap={1:90,2:44}[degree]
    num=sum(mult*comb(k,j) for j,mult in enumerate(coeff))
    return min(cap,v(num)-degree*v(Q)) if num else cap


def lift(bit):
    x=bit
    history=[bit]
    for e in range(1,76):
        old=x
        cand=[old,old+(1<<e)]
        fees=[estimate(k,WEIGHTS,1) for k in cand]
        require(min(fees)==e+1-P and max(fees)>min(fees),('lift',e,old,fees))
        x=cand[fees.index(max(fees))]
        history.append(x)
    return history


def index(k,census,a,d):
    # Independently reconstruct the translated product using the order
    # proposed by the local rational calculation. Failure aborts the run.
    _,cut,tag=census.degree(a,d)
    require(cut<=k and cut<1<<d,'cut')
    factors=parity_check.factors(a,d,cut)
    row=parity_check.normalized(k,factors,cut)
    expected=max(i for i,n in enumerate(row) if n)+1-sum(s==0 for _,s in factors)
    require(tag==expected,(k,a,d,tag,expected))
    return tag


def split(k,census,a,d):
    seq=[index(k,census,r,h) for r,h in [(a,d),(a,d+1),(a+(1<<d),d+1)]]
    loss=seq[0]+1-sum(seq[1:])
    require(loss in (0,2),('loss',k,a,d,seq))
    return seq


def predict(k):
    """At 138 and the two subsequent splits explicitly in the theorem."""
    require(k>=0,'allowance')
    answer=[(A,d) for d,ws in EARLY.items() for x,e in ws if k%(1<<e)==x]
    for depth,width,x,skip in [(70,74,EV,EVEN_SPLIT),(72,72,OD,ODD_SPLIT)]:
        if k%(1<<width)==x and k%(1<<(width+3))!=skip:
            if k%(1<<(width+2))==skip%(1<<(width+2)):answer.append((A+(1<<depth),depth+1))
            else:answer.append((A,depth))
    require(len(answer)<=1,'overlap')
    return answer


def check_side(bit):
    hist=lift(bit)
    k=hist[-1]
    c=local.Census(k,180)
    path=[]
    for d in range(8,15):
        data=split(k,c,A,d)
        path.append(data)
        if data==[3,2,2]:break
        require(data==[3,3,1],('left',k,d))
    require(path[-1]==[3,2,2],'no separation')
    m=len(path)
    beta=estimate(k,QUADRATIC,2)
    cost=A+v(comb(k,A))
    require(beta==m-P-1 and cost==142,'separation formula')
    D=(cost-beta)//2
    width=cost-D+P-1
    start=hist[width-1]
    expected=(72,72,OD) if bit else (70,74,EV)
    require((D,width,start)==expected,'late depth, width and word')
    checks=[]
    for i in range(8):
        z=start+(i<<width)
        for x in (z,z+(391<<(width+3))):
            require(estimate(x,WEIGHTS,1)>=cost-D,'word')
            require(estimate(x,QUADRATIC,2)==beta,'quadratic')
            require(A+v(comb(x,A))==cost,'cost')
            now=local.Census(x,180)
            early=[split(x,now,A,d) for d in range(8,8+m)]
            require(early==path,'earlier path changed')
            parent=split(x,now,A,D)
            after=split(x,now,A+(1<<D),D+1)
            if parent==[2,0,1]:mark='direct'
            elif parent==[2,0,3] and after==[3,1,1]:mark='next'
            elif parent==[2,0,3] and after==[3,2,2]:mark='divided'
            else:raise ArithmeticError(('new path',parent,after))
            if parent[2]==1:require(after==[1,1,1],'unused branch')
            address=A+(1<<D) if mark=='next' else A
            require(predict(x)==([] if mark=='divided' else [(address,D+int(mark=='next'))]),'prediction')
            if x==z:checks.append(dict(k=z,parent=parent,child=after,mark=mark))
            else:require((parent,after)==(checks[-1]['parent'],checks[-1]['child']),'upper bits')
            parity_check.binomial.cache_clear()
    tags=[item['mark'] for item in checks]
    require((tags.count('direct'),tags.count('next'),tags.count('divided'))==(6,1,1),'seven')
    return dict(parity=bit,earlyPath=path,separation=7+m,beta=beta,cost=cost,
                depth=D,width=width,base=start,choices=checks,lowWord=hist[18 if bit==0 else 10],
                adds=7<<(83-width-3))


def checks():
    old=json.loads(OLD.read_bytes())
    require(old['through']==71,'scope')
    earlier=[(x,e,A,d) for d,ws in EARLY.items() for x,e in ws]
    legacy=earlier+[(26589047229808068520014,75,A,70),(45478513161286649374798,76,A,70),
                    (83257445024243811084366,77,A+(1<<70),71)]
    match=[tuple(row) for row in old['losses'] if row[2]==A or (row[2:]==[A+2**70,71])]
    require(sorted(legacy)==sorted(match),'old table')
    for x,e,a,d in legacy:require(predict(x)==[(a,d)],'old example')
    words=[(x,e) for x,e,_,_ in earlier]+[(EV,74),(OD,72)]
    for i,(x,e) in enumerate(words):
        require(all((x-y)%(1<<min(e,h)) for y,h in words[:i]),'disjoint')
    earlyCount=sum(1<<(18-e) for _,e,_,_ in earlier)
    require(earlyCount==2645,'early count')
    sides=[check_side(b) for b in (0,1)]
    grid78=(11*4**38-32)//12+sides[0]['adds']
    grid59=3*4**37+sides[1]['adds']
    require(12*grid78==11*2**76+5344 and grid59==3*2**74+1792,'grid')
    files=[HERE,OLD,Path(local.__file__),Path(parity_check.__file__),Path(parity_check.parity.__file__)]
    return dict(scope='One address and two immediate right splits. No claim about other losses.',
                early=[list(row) for row in earlier],earlyCount18=earlyCount,matched=len(match),sides=sides,
                grid83={str(k):n for k,n in [(78,grid78),(59,grid59),(14,grid78+3*4**38),
                         (27,grid59+3*4**38)]},
                sha256={str(f.relative_to(HERE.parents[2])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--one':
        print('Local losses as (address, depth)',predict(int(sys.argv[2])))
        raise SystemExit
    result=checks()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:require(result==json.loads(OUT.read_bytes()),'report mismatch')
    else:require(sys.argv[1:]==['--probe'],'arguments')
    print('Matched',result['matched'],'classes through 71')
    for row in result['sides']:
        print(row['base'],row['separation'],row['beta'],row['depth'],row['width'],
              [v['mark'] for v in row['choices']])
    print('83-bit lower counts',result['grid83'])
