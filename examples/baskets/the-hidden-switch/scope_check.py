"""Check the state model in Python and against a separate Rust reader."""
from transport import here,desk,sha,send,build,visit,check,emit,need,sys,hashlib,TemporaryDirectory
from scope import sheet,links,load,mirror,explain,CUTS,cls,collision
from itertools import product,combinations
from collections import Counter
import json
last=desk/'price-of-a-call';divider=desk/'where-to-cut'
sys.path.insert(0,str(divider))
from field import window
def matrix(rows):
    good=[window(x,'GG')for x in rows]
    return [tuple(int(bool(w)and w[0]<=i<=w[1])for w in good)for i in CUTS]
def rows_of(c):return load((divider/'examples'/c).with_suffix('.json').read_bytes())['tests']
def encode(s):
    return 'audit '+' '.join(','.join(map(str,p))for p in s['pairs']+s['links'])
def value(r):return ' '.join(str(r[k])for k in ('status','assignments','qualifying','blind'))
def mint(mask):
    slot=[0];split={cls(i)for i in CUTS if mask>>i&1}
    for j in range(14):slot.append(slot[-1]+1+(j in split))
    vals=[[slot[cls(i)],slot[cls(i)]+((mask>>i)&1)]for i in CUTS]
    return vals
def permitted(x,y,cs):
    return all(x[i]!=y[j] for i in CUTS for j in CUTS if cs[i]!=cs[j])
def aware(p,v,cs):
    for col in (0,1):
        z=[r[j^col]for r,j in zip(p,v,strict=True)]
        if not permitted(z,z,cs):return False
    return True
def verify_result(data,r,cs):
    rows=data['pairs'];links=data['links']
    for key in ('good','bad'):
        if key in r:
            v=r[key]
            need(all(v[i]^v[j]==b for i,j,b in links),'unearned witness')
            need(aware(rows,v,cs)==(key=='good'),'wrong truth')
    if 'cycle'in r:
        deg=Counter();odd=0
        for item in r['cycle']:
            i,j,b=item['edge'];deg[i]+=1;deg[j]+=1;odd^=b
            if item['source']=='observation':need(item['edge']in links,'missing link')
            else:need(cs[i]!=cs[j]and any(rows[i][x]==rows[j][y] and x^y^b==1
                         for x,y in product((0,1),repeat=2)),'wrong implied edge')
        need(odd==1 and all(v%2==0 for v in deg.values()),'not a contradiction')
    if r['assignments']:
        need((r['blind']=='yes')==all(cs[i]==cs[j]or set(rows[i]).isdisjoint(rows[j])for i,j in combinations(CUTS,2)),'common reader')
def fixtures():
    x=mirror();need36=links();prefix=need36[:]
    yield 'quiet',sheet(x,[])
    yield 'all-same',sheet(x,need36)
    yield 'miss-15',sheet(x,need36[:15]+need36[16:])
    yield 'wrong-15',sheet(x,need36[:15]+[[15,26,1]]+need36[16:])
    yield 'contradiction',sheet(x,need36+[[15,26,1]])
    yield 'wide',sheet(mint(sum(1<<i for i in CUTS if not 16<=i<=27)),[])
    indirect=prefix[:15]+[[15,27,1],[26,27,1]]+prefix[16:]
    yield 'detour',sheet(x,indirect)
def scope_cases():
    x=mirror();a=links()
    for _,s in fixtures():yield s
    for k in range(37):yield sheet(x,a[:k])
    for j in range(36):
        u,v,b=a[j]
        yield sheet(x,a[:j]+a[j+1:])
        yield sheet(x,a[:j]+[[u,v,1]]+a[j+1:])
        yield sheet(x,a+[[u,v,1]])
    # Replace any single direct observation with a two-edge path, testing both parities.
    for u,v,_ in a:
        third=next(j for j in CUTS if j!=u and j!=v)
        for code in range(4):
            yield sheet(x,[s for s in a if s[:2]!=[u,v]]+[[u,third,code&1],[v,third,code>>1]])
    # All 2^12 subsets of a mixture of links.
    mix=[[15,26,0],[0,27,1],[15,27,0],[16,17,0],[26,27,1],[15,16,0],
         [18,23,1],[0,16,0],[18,0,0],[16,25,0],[26,23,1],[27,17,0]]
    for mask in range(1<<len(mix)):
        yield sheet(x,[v for j,v in enumerate(mix) if mask>>j&1])
    # Test closure with other alphabets, duplicate values and one-entry changes.
    for init in (x,[[cls(i)]*2 for i in CUTS],mint((1<<43)-1)):
        for i in CUTS:
            for col in (0,1):
                p=[r[:]for r in init];p[i][col]=(p[i][col]+1)%28
                yield sheet(p,[]);yield sheet(p,a)
def example_files(ref):
    stored={}
    for name,obj in fixtures():
        target=here/'examples'/(name+'.json')
        if '--seed'in sys.argv and not target.exists():
            target.parent.mkdir(exist_ok=True)
            with target.open('xb')as f:f.write(json.dumps(obj,separators=(',',':')).encode()+b'\n')
        need(load(target.read_bytes())==obj,'fixture drift')
        stored[name]=ref[encode(obj)]
    need([r['status'] for r in stored.values()]==['open','clear','open','broken','inconsistent','clear','clear'],'statuses')
    return stored
def charge_rows():
    outside=sum(1<<i for i in CUTS if i<15 or i>27)
    for m in range(1<<13):
        for o in (0,1,1<<42,outside):
            yield (m<<15)|o
def scope_check():
    cs=matrix(rows_of('seven'))
    need(len(set(cs))==14 and all((x==y)==(cls(i)==cls(j))
        for i,x in enumerate(cs) for j,y in enumerate(cs)),'prior distinction profile')
    expected={}
    for s in scope_cases():
        key=encode(s)
        if key in expected:continue
        r=explain(s);verify_result(s,r,cs);expected[key]=r
    grouped=Counter(r['status']for r in expected.values())
    stored=example_files(expected)
    trial=[(q,value(r))for q,r in expected.items()]
    best=[-1]*29
    for mask in charge_rows():
        tags=mint(mask)
        seen={}
        for i,pair in enumerate(tags):
            need((pair[0]!=pair[1])==bool(mask>>i&1),'prescribed flip')
            for y in pair:need(seen.setdefault(y,cs[i])==cs[i],'same symbol, different signature')
        size=len(seen)
        need(set(seen)==set(range(size)),'gap in allocation')
        best[size]=max(best[size],mask.bit_count())
        trial.append(('vary '+format(mask,'043b')[::-1],str(size)))
    need(best[14:]==[0]+list(range(30,44)),'frontier')
    bad=['','wrong','vary 01','vary '+'2'*43,'audit 0,1','audit '+'0,0 '*43+'43,0,0','audit '+'0,0 '*43+'1,3,2']
    trial.extend((q,'invalid')for q in bad)
    q,a=map(list,zip(*trial,strict=True));need(len(q)==len(set(q)),'duplicate query')
    pos=q.index(encode(dict(fixtures())['miss-15']))
    return q,a,pos,dict(statuses=grouped,allocationTests=32768,maximum=best[14:],fixtures=stored)

def main():
    q,a,pos,details=scope_check()
    digest=hashlib.sha256();visit(digest,q,a)
    with TemporaryDirectory()as tmp:
        for level in (0,3):check(build(tmp,here/'switch.rs',level),q,a,pos)
    emit(dict(b=26,digest=digest.hexdigest(),folder='two-dates-at-a-time',
        control=dict(index=pos+1,request=q[pos],answer=a[pos]),requests=len(q),invalid=a.count('invalid'),
        orders=['forward','reverse'],levels=[0,3],details=details,
        source={p.name:sha(p)for p in [here/'scope_check.py',here/'scope.py',here/'switch.rs',here/'transport.py',
          divider/'field.py',divider/'examples/seven.json',desk/'one-step-away/readers.py',desk/'quiet-line/compare.py']}),
        'rows26.json')
if __name__=='__main__':main()
