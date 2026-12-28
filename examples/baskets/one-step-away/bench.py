"""Find all perfect layouts without assuming their shapes. Rebuild the active grant intervals from distances."""
from readers import here,desk,build,sha,need,TemporaryDirectory,send,check,visit,emit,hashlib
from collections import Counter
from itertools import chain
V=range(128)
def D(x,y):return (x^y).bit_count()
def neighbors(y):return [x for x in V if D(x,y)<=1]
def enumerate_all():
    balls=[sum(1<<s for s in neighbors(x)) for x in V]
    sources=[neighbors(s) for s in V]
    order=sorted(V,key=int.bit_count)
    def extend(claimed,rows):
        s=next((s for s in order if not (claimed>>s)&1),None)
        if s is None:
            need(len(rows)==15,'volume')
            yield sorted(rows)
        else:
            for x in sources[s]:
                if not balls[x]&claimed:
                    yield from extend(claimed|balls[x],rows+[x])
    yield from extend(balls[0],[])
def index(xs):return ','.join(map(str,xs))
def layers(layouts):
    for rows in layouts:
        full=[0]+rows
        packet=rows.copy()
        for d in range(8):
            if d:packet.extend(x^(1<<(d-1)) for x in full)
            need(len(set(packet))==len(packet)==15+16*d and 0 not in packet,'repeated label')
            counts=[sum(D(x,s)<=1 for x in [0]+packet) for s in V]
            need(set(counts)=={d+1},'irregular layout')
            yield f'{index(rows)} {d}',index(sorted(packet))+' '+''.join(map(str,counts))
def requests(layouts):
    for rows in layouts:
        for erased in [None]+rows:
            keep=[x for x in rows if x!=erased]
            grants=' '.join(f'{x}={x.bit_count()//2}' for x in keep)
            spread=Counter()
            for s in V:
                w=min(D(s,x) for x in [0]+keep)
                spread[w]+=1
                # The interval has endpoints floor((|S| ± distance)/2).
                a=(s.bit_count()-w)//2
                u=(s.bit_count()+w)//2
                need(a>=0 and u-a==w and u<=s.bit_count(),'interval')
                yield f'hold 7 {s} 0 0 {grants}',f'ok {a} {u} {w} {s.bit_count()+w} {a} {s.bit_count()-u} {w}'
            need(spread==({0:16,1:112} if erased is None else {0:15,1:105,2:7,3:1}),spread)
def run():
    layouts=sorted(enumerate_all())
    need(len(layouts)==len({tuple(xs)for xs in layouts})==30,'census')
    # Every configuration has a complement pair for each included triple.
    for xs in layouts:
        need(sum(x.bit_count()==3 for x in xs)==7 and all(127-x in xs+[0] for x in xs),'shape')
    q,a=map(list,zip(*layers(layouts)))
    req,ans=map(list,zip(*requests(layouts)))
    test=next(i for i,t in enumerate(ans) if t.split()[3]=='3')
    digest=hashlib.sha256();visit(digest,q,a);visit(digest,req,ans)
    with TemporaryDirectory()as work:
        for level in (0,3):
            exe=build(work,here/'layouts.rs',level)
            # A standalone enumeration has no input order to reverse.
            got=send(exe,[])
            need(got==[x+' '+y for x,y in zip(q,a,strict=True)],'layout census')
            check(build(work,desk/'quiet-line/reader.rs',level),req,ans,test)
    report=dict(b=22,folder='below-the-roof',layouts=layouts,deletions=450,
        requests=len(req),unique=len(set(req)),layerLists=len(q),digest=digest.hexdigest(),
        control=dict(index=test+1,request=req[test],answer=ans[test]),
        source={p.name:sha(p)for p in [here/'bench.py',here/'layouts.rs',desk/'quiet-line/reader.rs',here/'readers.py',desk/'quiet-line/compare.py']},
        levels=[0,3],orders=['forward','reverse'])
    emit(report,'rows22.json')
if __name__=='__main__':run()
