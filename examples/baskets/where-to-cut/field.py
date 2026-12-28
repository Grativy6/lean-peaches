"""Read a saved position test against an external question. No third-party packages."""
import sys,argparse,json
from functools import lru_cache
from pathlib import Path
FORMAT='cut-lab/1'
FULL=[7,25,97,42,82,76,52,120,102,30,85,45,51,75,127]
CORE={'G':FULL,'V':list(range(1,16)),'P':[1,2,3],'W':[1,2],'B':[1]}
MODES=('GG','VV','PP','WW','BB','PW','WP')
def limits(mode):
    return tuple(len(CORE[c])for c in mode)
def viable(m,mode):
    a,b=limits(mode)
    return list(range(a,m-b+1))
def budget(m,mode):
    r=len(viable(m,mode))
    return (r+1,(r+1)//2+(r+1)%2 if r else 0)
def witness(m,mode,lo,hi):
    a,b=limits(mode)
    if not a<=lo<=hi<=m-b:raise ValueError('infeasible target interval')
    return [0]*(lo-a)+CORE[mode[0]]+[0]*(hi-lo)+CORE[mode[1]]+[0]*(m-hi-b)
def minimum(m,mode):
    k,n=budget(m,mode)
    a,b=limits(mode)
    return [witness(m,mode,a+t,min(m-b,a+t+n-1)) for t in range(n)]
@lru_cache(None)
def targets(c):
    if c=='G':return [s for s in range(128)if s.bit_count()>1]
    if c=='V':return list(range(1,16))
    return [0,1]if c=='B'else[0,1,2]
@lru_cache(None)
def supports(c,x):
    if c=='G':return tuple(s for s in targets(c) if (s^x).bit_count()<=1)
    if not x:return ()
    if c=='V':return (x,)
    if c=='P':return (x-1,)
    if c=='W':return tuple(s for s in range(3)if s+x!=3)
    return ((0,1),(0,),(1,))[x-1]
def earliest(c,rows):
    # Compute the first position for every obligation separately.
    locations={}
    for j,x in enumerate(rows,1):locations.setdefault(x,j)
    stamp={}
    for x,pos in locations.items():
        for s in supports(c,x):stamp[s]=min(pos,stamp.get(s,pos))
    return max((stamp.get(s,len(rows)+1)for s in targets(c)))
def window(rows,mode):
    lo=earliest(mode[0],rows);hi=len(rows)-earliest(mode[1],rows[::-1])
    return [lo,hi]if lo<=hi else []
def numbers(m,mode):
    rank={x:i+1 for i,x in enumerate(viable(m,mode))}
    return [rank.get(j,0)for j in range(m+1)]
def make(mode,m,tests=None):
    return dict(format=FORMAT,model=mode,length=m,tests=minimum(m,mode)if tests is None else tests)
def load(raw):
    if len(raw)>65536:raise ValueError('suite larger than 64 KiB')
    def object_only(kvs):
        data=dict(kvs)
        if len(data)!=len(kvs):raise ValueError('repeated field')
        return data
    return json.loads(raw,object_pairs_hook=object_only)
def assess(mode,m,obj):
    if mode not in MODES or type(m)!=int or not 0<=m<=60:raise ValueError('unknown scope')
    if type(obj)!=dict or set(obj)!={'format','model','length','tests'}:raise ValueError('wrong fields')
    if (obj['format'],obj['model'],obj['length'])!=(FORMAT,mode,m) or type(obj['length'])!=int:raise ValueError('wrong question')
    top=127 if mode=='GG'else 15 if mode=='VV'else 3
    tests=obj['tests']
    if type(tests)!=list or len(tests)>64:raise ValueError('expected up to 64 lists')
    for t in tests:
        if type(t)!=list or len(t)!=m or any(type(i)!=int or not 0<=i<=top for i in t):raise ValueError('bad row')
    ranges=[window(t,mode)for t in tests]
    columns=[''.join('1' if r and r[0]<=i<=r[1] else '0' for r in ranges) for i in range(m+1)]
    slots,n=budget(m,mode)
    result=dict(status='complete',records=len(tests),minimum=n,slots=slots,bits=(slots-1).bit_length(),
                windows=ranges,distinct=len(set(columns)))
    for i in viable(m,mode):
        j=next((s for s in range(m+1) if i!=s and columns[i]==columns[s]),None)
        if j is None:continue
        changed=numbers(m,mode);changed[i]=changed[j]
        extra=witness(m,mode,i,i)
        result.update(status='miss',fault=dict(redirect=[i,j],marks=changed,sameAnswers=columns[i],test=extra))
        break
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('model',choices=MODES,help='Expected pair of tests, first parcel then second')
    p.add_argument('length',type=int,help='Expected number of rows')
    p.add_argument('input',type=Path,help='JSON exported by the desk')
    args=p.parse_args()
    try:
        with args.input.open('rb') as f: question=load(f.read(65537))
        result=assess(args.model,args.length,question)
        print(json.dumps(result,indent=2))
        if result['status']!='complete':raise SystemExit(1)
    except (ValueError,OSError,RecursionError) as e:
        print(json.dumps(dict(status='invalid',reason=str(e))));raise SystemExit(2)
