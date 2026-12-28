"""Find the smallest label set by testing every equivalence relation on the rows."""
from pathlib import Path
import json,base64
from functools import lru_cache
from itertools import combinations
from collections import Counter
from orders import need

def group(values):
    keys=[];row=[]
    for v in values:
        if v not in keys:keys.append(v)
        row.append(str(keys.index(v)))
    return ''.join(row)
def captured():
    f=Path(__file__).resolve().parent.parent/'which-reader/examples/builds.json'
    d=json.loads(f.read_bytes())
    items=d['builds']
    need(len(items)==6 and d['schema']=='which-reader/1','reader inventory')
    columns={n:group([(base64.b64decode(r['events'][k]['stdout_b64'],validate=True),
                       base64.b64decode(r['events'][k]['stderr_b64'],validate=True),
                       r['events'][k]['status'])for r in items])for n,k in (('edit','edit'),('info','info'),('warning','control'))}
    columns.update(revision=group([r['revision']for r in items]),profile=group([r['profile']for r in items]),
                   image=group([(r['main_sha256'],r['length'])for r in items]),row='012345')
    need(columns==dict(edit='000000',info='000000',warning='001111',revision='001122',
      profile='010101',image='012323',row='012345'),'observation drift')
    return columns

def codes(n):
    if n==0:
        yield ''
    else:
        for prefix in codes(n-1):
            for x in range(len(set(prefix))+1):yield prefix+str(x)
@lru_cache(None)
def equal(s):
    return sum(1<<k for k,(a,b)in enumerate(combinations(s,2))if a==b)
@lru_cache(None)
def labels(n):
    return sorted((len(set(x)),equal(x))for x in codes(n))
@lru_cache(None)
def cost(n,required,forbidden):
    if required & forbidden:return '.'
    for k,joined in labels(n):
        if (joined&required)==required and not (joined&forbidden):return str(k)
    raise ValueError('no complete enumeration')
def respond(r,w,t):
    a,b,target=map(equal,(r,w,t))
    forbidden=a&~target
    return cost(len(r),a&b,forbidden)+' '+cost(len(r),b,forbidden)
def cases(b):
    c=captured();work=[];score=Counter();rows=list(codes(6))
    need(len(rows)==203,'all partitions on 6')
    for t in dict.fromkeys(c.values()):
        for r in rows:
            for w in rows:
                result=respond(r,w,t);score[result]+=1
                work.append((r+' '+w+' '+t,result))
    examples={}
    for x,r in c.items():
        for y,w in c.items():
            for z,t in c.items():examples[x+'/'+y+'/'+z]=respond(r,w,t)
    extras=[('001122','011220','011220'),('012323','012323','001122'),
            ('012323','012345','001122')]
    # Four carried files with no new invocation. 4 is the additional target "no run".
    for w in ['0123230123','0000001111','0123234567']:
        extras.append(('0123230123',w,'0123234444'))
    for row in extras:work.append((' '.join(row),respond(*row)))
    bad=[('','invalid'),('00 0 1','invalid'),('3 3 .','invalid'),('00  00 00','invalid'),('1 1 1 1','invalid')]
    need([a for q,a in work[-6:]]==['2 3','. .','2 2','. .','2 2','2 2'],'controls')
    return work+bad,bad,dict(captured=c,partitions=len(rows),tables=len(work)-6,counts=score,
         cases=examples,controls=work[-6:]),len(work)-6
