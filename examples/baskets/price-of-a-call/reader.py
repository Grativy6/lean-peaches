"""Individually sampled tests of a seven-flag divider. Standard library only."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'where-to-cut'))
from field import load,window,witness
MODE='call-sheet/1'
ACTIVE=range(15,28)
CUTS=range(43)
PAIRS=[(i,j) for i in ACTIVE for j in CUTS if j not in ACTIVE or i<j]
def group(i):return i-14 if i in ACTIVE else 0
def valid(w,i):return int(bool(w) and w[0]<=i<=w[1])
@lru_cache(None)
def span(xs):return tuple(window(xs,'GG'))
def verify(x,error):
    if not x:raise ValueError(error)
def unpack(data):
    verify(type(data)==dict and set(data)=={'format','model','length','tests'} and
           (data['format'],data['model'],data['length'])==(MODE,'GG',42) and type(data['length'])==int,'expected GG length 42')
    tests=data['tests']
    verify(type(tests)==list and len(tests)<=64,'invalid test count')
    rows=[];masks=[];windows=[]
    for note in tests:
        verify(type(note)==dict and set(note)=={'rows','cuts'},'invalid test')
        r=note['rows'];c=note['cuts']
        verify(type(r)==list and len(r)==42 and all(type(x)==int and 0<=x<128 for x in r),'invalid rows')
        verify(type(c)==list and all(type(x)==int and x in CUTS for x in c) and c==sorted(set(c)),'need unique increasing cuts')
        rows.append(tuple(r));masks.append(frozenset(c));windows.append(span(tuple(r)))
    verify(len(set(rows))==len(rows),'combine calls to the same ordered list first')
    return masks,windows
def plan(entries):
    tests=[dict(rows=witness(42,'GG',l,h),cuts=[i for i in CUTS if a<=group(i)<=b or c<=group(i)<=d])
           for l,h,a,b,c,d in entries]
    return dict(format=MODE,model='GG',length=42,tests=tests)
def miss(data,t,i):
    out=dict(data,tests=[dict(x,cuts=x['cuts'][:])for x in data['tests']])
    out['tests'][t]['cuts'].remove(i)
    return out
def fault(masks,wins,pair):
    # Move j onto the single live index i. Other outside positions remain on mark zero.
    i,j=pair
    marks=[group(v)for v in CUTS]
    marks[j]=marks[i]
    rows=[]
    for called,w in zip(masks,wins,strict=True):
        table=[0]+[valid(w,x)for x in ACTIVE]
        if j in called:table[marks[j]]=valid(w,j)
        verify(all(table[marks[k]]==valid(w,k)for k in called),'fault did not fit')
        rows.append(''.join(map(str,table)))
    return {'merge':[i,j],'marks':marks,'lookup':rows,'challenge':witness(42,'GG',i,i)}
def inspect(data):
    masks,wins=unpack(data)
    pairs={(i,j):[t for t,(s,w)in enumerate(zip(masks,wins,strict=True))
                  if i in s and j in s and valid(w,i)!=valid(w,j)]for i,j in PAIRS}
    missing=[pair for pair,hits in pairs.items()if not hits]
    counts=Counter(map(len,pairs.values()))
    return dict(status='miss'if missing else'complete',lists=len(masks),calls=sum(map(len,masks)),
       pairs=len(PAIRS),missed=len(missing),multiplicity={str(k):counts[k] for k in sorted(counts)},
       live=sum(i in ACTIVE for cuts in masks for i in cuts),
       outside=sum(i not in ACTIVE for cuts in masks for i in cuts),
       fault=fault(masks,wins,missing[0])if missing else None)
def main():
    if len(sys.argv)!=2:raise SystemExit('usage: python3 -B reader.py path/to/call-sheet.json')
    try:
        with Path(sys.argv[1]).open('rb')as file:obj=load(file.read(65537))
        r=inspect(obj);print(json.dumps(r,indent=2))
        return int(r['status']!='complete')
    except (ValueError,OSError,RecursionError)as e:
        print(json.dumps(dict(status='invalid',reason=str(e))));return 2
if __name__=='__main__':sys.exit(main())
