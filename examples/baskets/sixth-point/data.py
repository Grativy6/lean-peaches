"""Exact stencil experiments. Each rank is computed by integer row reduction."""
from math import gcd
from kernel import ROOT,require
import hashlib,json

OFF=[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]
X=[-25,-15,-5,5,15,25]
SETS=[
    ('Parabola',[(x,(x*x-375)//25) for x in X],3),
    ('Circle',[(-25,0),(-15,-20),(15,-20),(25,0),(15,20),(-15,20)],3),
    ('Row',[(x,0)for x in X],3),
    ('One box',[(0,0)]*6,12)]
def sites(p,h):return [[(x+h*a,y+h*b)for a,b in OFF]for x,y in p]
def row(p):
    x,y=p
    return x*x,x*y,y*y,x,y,1

def extend(base,r):
    for pivot in base:
        j,z=pivot
        if r[j]:
            r=[z[j]*v-r[j]*u for u,v in zip(z,r)]
            g=gcd(*r)
            if g:r=[w//g for w in r]
    j=next((k for k,v in enumerate(r)if v),None)
    return base if j is None else base+[(j,r)]
def flags(boxes):
    rows=[[row(t)for t in b]for b in boxes]
    def walk(base,i):
        if i==len(boxes):
            yield len(base);return
        for r in rows[i]:
            yield from walk(extend(base,r),i+1)
    return bytes(walk([],0))

def choose(boxes):
    base=[];choice=[];counts=[]
    for b in boxes:
        good=[(j,extend(base,row(p))) for j,p in enumerate(b)]
        good=[(i,eb)for i,eb in good if len(eb)>len(base)]
        counts.append(len(good))
        i,base=good[0]
        choice.append(i)
    return choice,counts

def certify(boxes):
    bank=OFF[:]
    def rank(xs):
        m=[]
        for p in xs:m=extend(m,row(p))
        return len(m)
    require(rank(bank)==6,'initial')
    choices=[]
    for b in boxes:
        wins=[i for i,p in enumerate(b) if rank(bank[1:]+[p])==6]
        require(wins,'basis exchange')
        choices.append(wins[0])
        bank=bank[1:]+[b[wins[0]]]
    return choices
def data():
    result=[]
    for title,pts,h in SETS:
        boxes=sites(pts,h)
        for b in boxes:require(flags([[p]for p in b])==bytes([6]),'local stencil')
        best,counts=choose(boxes)
        seq=flags(boxes);q=certify(boxes)
        require(len(seq)==46656 and seq[0]<6,'centers')
        for win in [q,best]:
            ind=sum(v*(6**(5-k))for k,v in enumerate(win))
            require(seq[ind]==6,'sample')
        if title=='One box':require(seq.count(6)==720,'coincident count')
        result.append(dict(title=title,centers=pts,step=h,ranks=[seq.count(j) for j in range(7)],
           grow=best,options=counts,exchange=q,sha=hashlib.sha256(seq).hexdigest()))
    return result
if __name__=='__main__':
    ds=data()
    require(json.loads(json.dumps(ds))==json.loads((ROOT/'examples/stencils.json').read_text()),'data')
    for p in ds:print(p['title'],'full',p['ranks'][6],'growth choices',p['options'],'exchange',p['exchange'],p['sha'])
    print('PASS all 186624 ordered selections. The counts are finite experiments. The theorems cover all neighborhoods.')
