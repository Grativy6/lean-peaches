"""Exhaust interval pairings and compare truth tables with panels.rs. No history files used."""
from transport import here,desk,build,TemporaryDirectory,sha,need,emit,visit,hashlib,sys,check
from field import CORE,FULL,MODES,minimum,viable,budget,make,window,assess,witness,load
from itertools import product
from collections import Counter
import json
def hist(n):
    # Pair from the largest remaining boundary down. The set of row tests active
    # at a given cut is computed by testing membership in the intervals directly.
    count=[0]*(2*n+1)
    def combine(free,rows):
        if not free:
            seen={tuple(i<=k<j for i,j in rows)for k in range(2*n)}
            count[len(seen)]+=1
            return
        j=free[-1]
        for k,i in enumerate(free[:-1]):combine(free[:k]+free[k+1:-1],rows+[(i,j)])
    combine(list(range(2*n)),[])
    denom=1
    for k in range(n):denom*=2*k+1
    need(sum(count)==denom,'pairing coverage')
    return count
def rows():
    for mode in MODES:
        for m in range(61):
            slots,_=budget(m,mode)
            both=len(set(viable(m,mode))|set(viable(m,mode[::-1])))+1
            a,b=[len(CORE[c])for c in mode]
            need(both==slots+min(abs(a-b),slots-1),'two order bound')
            yield 'marks '+mode+' '+str(m),f'{slots} {both}'
            if mode in ('GG','VV'):
                for u in viable(m,mode):
                    for v in range(u,m-b+1):
                        data=witness(m,mode,u,v)
                        need(window(data,mode)==[u,v],'witness shape')
                        yield 'cut '+mode+' '+' '.join(map(str,data)),f'{u} {v}'
                yield 'cut '+mode+' 0'*m,'-'
            elif m<=7:
                # Record the full set of distinct outcomes across every ticket stream.
                spans=set()
                for items in product(range(4),repeat=m):
                    w=window(items,mode)
                    spans.add(tuple(w))
                    yield ('cut '+mode+' '+' '.join(map(str,items))).rstrip(),' '.join(map(str,w))or'-'
                need(spans=={()}|{(i,j)for i in viable(m,mode)for j in viable(m,mode)if i<=j},'interval family')
            else:
                for data in minimum(m,mode):
                    yield 'cut '+mode+' '+' '.join(map(str,data)),' '.join(map(str,window(data,mode)))
    for err in ['', 'pair 0','pair 8','marks PW 61','marks VW 5','cut GG 128','cut PP 01','cut BB 4','cut PW'+' 0'*61]:
        yield err,'invalid'

def check_stamp(test,m,mode):
    answer=assess(mode,m,test)
    if answer['status']=='complete':return answer
    f=answer['fault'];i,j=f['redirect']
    need(i!=j and f['marks'][i]==f['marks'][j]and max(f['marks'])<answer['slots'],'counterfeit storage')
    for e in answer['windows']:
        def bit(k):return bool(e and e[0]<=k<=e[1])
        groups={}
        for k,v in enumerate(f['marks']):need(groups.setdefault(v,bit(k))==bit(k),'fault caught early')
    need(window(f['test'],mode)==[i,i],'reopening')
    return answer
def controls():
    total=drops=0
    for mode in MODES:
        for m in range(61):
            tests=minimum(m,mode)
            a=check_stamp(make(mode,m,tests),m,mode)
            need(a['status']=='complete'and a['records']==a['minimum'],'minimal set')
            total+=1
            for i in range(len(tests)):
                part=tests[:i]+tests[i+1:]
                need(check_stamp(make(mode,m,part),m,mode)['status']=='miss','unneeded test')
                drops+=1
    trials={}
    optimum=make('GG',42)
    for tag,fixture,output in [('seven',optimum,'complete'),
              ('duplicate',make('GG',42,optimum['tests'][:6]+optimum['tests'][0:1]),'miss'),
              ('every-boundary',make('GG',42,[witness(42,'GG',i,i)for i in range(15,28,2)]),'miss'),
              ('five',make('PW',5),'complete')]:
        path=here/'examples'/(tag+'.json')
        if '--seed' in sys.argv and not path.exists():
            path.parent.mkdir(exist_ok=True)
            with path.open('xb') as f:f.write((json.dumps(fixture,separators=(',',':'))+'\n').encode())
        need(load(path.read_bytes())==fixture,tag)
        obj=check_stamp(fixture,fixture['length'],fixture['model'])
        need(obj['status']==output,tag)
        trials[tag]=obj
    ch=trials['every-boundary']['windows']
    need(sorted(k for x,y in ch for k in (x,y+1))==list(range(15,29)),'unwatched border')
    invalid=[None,{},dict(optimum,length=41),dict(optimum,length=42.0),dict(optimum,model='VV'),
             dict(optimum,tests=[[True]*42]),dict(optimum,tests=[[128]*42]),
             dict(optimum,tests=[[0]*41]),dict(optimum,tests=[[0]*42]*65),dict(optimum,approved=True)]
    for bad in invalid:
        try:assess('GG',42,bad)
        except ValueError:continue
        raise ValueError('wrong scope accepted')
    for b in [b'{"length":1,"length":42}',b' '*65537]:
        try:load(b)
        except ValueError:continue
        raise ValueError('bad bytes')
    return dict(fixtures=trials,good=total,deletions=drops,invalid=len(invalid)+2)
def run():
    # Bind the witness to Seven.lean by comparing the actual truth rows via two tray parses.
    import re
    for ext in ('lean','v'):
        s=(desk/'one-step-away'/('Seven.'+ext)).read_text()
        bits=[m.split() for m in re.findall(r'\(bits7 ((?:true |false ){6}(?:true|false))\)',s)]
        need([sum((v=='true')<<j for j,v in enumerate(xs))for xs in bits]==FULL,'wrong tray order')
    counts=[hist(k) for k in range(1,8)]
    table=[('pair '+str(i+1),','.join(map(str,v)))for i,v in enumerate(counts)]
    table.extend(rows())
    req,ans=map(list,zip(*table,strict=True));del table
    need(len(req)==len(set(req)),'duplicate query')
    probe=req.index('cut PW 1 2 3 1 2')
    digest=hashlib.sha256();visit(digest,req,ans)
    with TemporaryDirectory() as temp:
        for level in (0,3):check(build(temp,here/'panels.rs',level),req,ans,probe)
    rec=dict(b=22,folder='below-the-roof',requests=len(req),invalid=ans.count('invalid'),digest=digest.hexdigest(),
      control=dict(index=probe+1,request=req[probe],answer=ans[probe]),levels=[0,3],orders=['forward','reverse'],
      source={p.name:sha(p)for p in [here/'panel_check.py',here/'field.py',here/'transport.py',here/'panels.rs',desk/'quiet-line/compare.py',desk/'one-step-away/readers.py',desk/'one-step-away/Seven.lean',desk/'one-step-away/Seven.v']},
      histogram=counts,queries=dict(Counter(q.split(' ')[0]for q in req)),controls=controls())
    emit(rec,'rows22.json')
if __name__=='__main__':run()
