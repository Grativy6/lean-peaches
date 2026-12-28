"""Exhaustive small-mail reader. Use - for an empty envelope."""
from collections import Counter,defaultdict
from functools import lru_cache
from math import prod
from pathlib import Path
import json,sys,re
MAX_INPUT=23
VALUE=1000000

def need(c,e):
    if not c:raise ValueError(e)

def parts(left,start,limit=1):
    # Each even part uses its own length in slips. Each odd part uses half its length rounded up.
    yield ()
    for f in range(start,left//limit+1):
        for rest in parts(left-limit*f,f,limit):
            yield (f,)+rest

def shapes(cap):
    for ev in parts(cap-6,1,2):
        for od in parts(cap-2*sum(ev),2):
            if len(od)>=3 and len(od)%2==1:
                yield tuple(sorted([2*v for v in ev]+[2*v-1 for v in od]))

def slips(ns):
    m=prod(n//2+1 for n in ns if n%2==0)
    u=[];v=[]
    for n in ns:
        a=1+n//2
        if n%2:
            v.extend(m*j*(a+1-j)for j in range(1,a+1))
        else:
            for j in range(1,a):
                u.extend([j*(m//a),m-j*(m//a)])
    return tuple(sorted(u)),tuple(sorted(v))

def drops(pair):
    yield pair
    for j,bag in enumerate(pair):
        for k,x in enumerate(bag):
            if k and bag[k-1]==x:continue
            yield pair[:j]+(bag[:k]+bag[k+1:],)+pair[j+1:]

def bill(pair,source):
    changes=[]
    for side,live,true in zip('AB',pair,source,strict=True):
        a=Counter(live);b=Counter(true)
        lost=list((b-a).elements());extra=list((a-b).elements())
        changes.extend((side,x,y)for x,y in zip(extra+[0]*len(lost),lost+[0]*len(extra))if x or y)
    return changes

@lru_cache(maxsize=3)
def catalog(cap):
    index=defaultdict(list)
    for ns in shapes(cap):
        true=slips(ns)
        for key in drops(true):index[key].append((true,ns))
    return index

def suggestions(pair,budget=1):
    need(0<=budget<=2,'budget must be 0, 1 or 2')
    n=sum(map(len,pair))
    need(n<=MAX_INPUT,'outside the 23-slip input window')
    if budget==1:
        idx=catalog(MAX_INPUT+1)
        # Any legal one-edit pair leaves identical mail after dropping at most one from each.
        pool={a for key in drops(pair) for a in idx.get(key,())}
    else:
        pool=((slips(ns),ns)for ns in shapes(n+budget))
    return sorted(((ns,true,changes)for true,ns in pool if len(changes:=bill(pair,true))<=budget),
                  key=lambda v:(len(v[2]),v[0]))

def show(xs):return ','.join(map(str,xs))or'-'
def encode(pair):return ' '.join(map(show,pair))
def parse(line):
    raw=line.split(' ')
    need(len(raw)==2 and all(re.fullmatch(r'-|[1-9][0-9]{0,6}(,[1-9][0-9]{0,6})*',s)for s in raw),'syntax')
    pair=tuple(tuple(sorted(map(int,s.split(','))))if s!='-'else()for s in raw)
    need(sum(map(len,pair))<=MAX_INPUT and all(x<=VALUE for row in pair for x in row),'outside')
    return pair

def line(pair):
    candidates=suggestions(pair)
    need(len(candidates)<2,'unexpected rival')
    if not candidates:return 'none'
    ns,truth,changes=candidates[0]
    action=' '.join(map(str,changes[0]))if changes else'clean'
    return 'candidate '+show(ns)+' '+action

def report(pair,budget):
    rows=suggestions(pair,budget)
    return {'format':'two-bags/1','maxEdits':budget,'received':pair,
        'status':'none'if not rows else'unique'if len(rows)==1 else'open',
        'candidates':[dict(lengths=ns,original=truth,edits=[dict(envelope=s,remove=x or None,restore=y or None)for s,x,y in changes])
                      for ns,truth,changes in rows]}
def compare_report(path,expected):
    # Python's equality operator equates True, 1 and 1.0. Compare typed JSON, with unique fields.
    def obj(items):
        m=dict(items)
        need(len(m)==len(items),'duplicate report field')
        return m
    def reject(token):raise ValueError('expected integer data')
    with path.open('rb')as f:raw=f.read(524289)
    need(len(raw)<=524288,'report too large')
    actual=json.loads(raw.decode('utf-8'),object_pairs_hook=obj,parse_float=reject,parse_constant=reject)
    def canonical(x):return json.dumps(x,sort_keys=True,allow_nan=False,separators=(',',':'))
    need(canonical(actual)==canonical(expected),'report mismatch')

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('A');p.add_argument('B');p.add_argument('--budget',type=int,choices=range(3),default=1)
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    try:
        result=report(parse(a.A+' '+a.B),a.budget)
        if a.compare is not None:compare_report(a.compare,result)
    except (ValueError,OSError,RecursionError) as ex:
        print(json.dumps({'status':'invalid','reason':str(ex)}))
        sys.exit(2)
    print(json.dumps(result,indent=2))
    sys.exit(0 if result['status']=='unique'else 1)
