"""Issue or replay a record for Which clock? using only integer coordinates."""
from arc import *
import argparse,sys
from copies import wiring,groups
sys.path.insert(0,str(kit/'the-lost-slip'))
from lostmail import compare_report
X5=[0,2,4,7,10]
def layout(size):
    need(size in (7,9,13,15,17),'choose 7, 9, 13, 15 or 17 transmissions')
    return (list(range(11))if size==15 else X5[:3]if size==7 else X5),{13:2,17:3}.get(size,1)
def plan(size,n,source):
    xs,k=layout(size)
    labels=xs+[i for i in range(11,15)for _ in range(k)]
    need(len(labels)==size,'cost')
    a,b=choose(n)
    return [dict(slot=j+1,label=NAMES[i],origin=NAMES[i]if source else str(j+1),a=str(a[i]),b=str(b[i]))for j,i in enumerate(labels)]
def report(size,n,source,word):
    _,k=layout(size)
    need(len(word)==2*k and all(v in 'HL?' for v in word),'use H, L or ? for each Y1 and Y2 copy in that order')
    packet=plan(size,n,source)
    chosen=iter(word)
    for row in packet:
        v=next(chosen)if row['label']in ('Y1','Y2')else'H'
        row['received']={'H':row['a'],'L':row['b'],'?':None}[v]
    ids=list(dict.fromkeys(r['origin']for r in packet))
    bad=[j for j in ids if len({r['received']for r in packet if r['origin']==j})>1]
    costs=None if bad else [list(dict.fromkeys(r['origin']for r in packet if r['received']!=r[t]))for t in ('a','b')]
    allowed=[bool(costs and len(q)<=1)for q in costs]if costs else [False,False]
    certified=not source and (size==17 or size==13 and n>=12)
    status=('inconsistent copies'if bad else 'both fit'if all(allowed)
         else 'type forced'if certified and allowed[0]else 'reference fits'if allowed[0]else 'line fits'if allowed[1]else 'neither example fits')
    need(not(certified and all(allowed)),'counterexample to the model')
    return dict(format='clock-claim/1',digits=n,slots=size,fault='source'if source else 'slot',
        allowance=1,word=word,rows=packet,conflicts=bad,changes=costs,examples=allowed,
        protectionForReference=certified,status=status)
def instructions():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('size',type=int)
    p.add_argument('word',help='H for reference time, L for line time, ? for no stamp. Give each copy of Y1 then each copy of Y2.')
    p.add_argument('--digits',type=int,default=12)
    p.add_argument('--source',action='store_true',help='one source per label, copied after a possible fault')
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    try:
        r=report(a.size,a.digits,a.source,a.word)
        if a.compare:compare_report(a.compare,r)
    except (ValueError,OSError,RecursionError)as e:
        print(pack(dict(status='invalid',reason=str(e))));return 2
    print(pack(r))
    return 0
if __name__=='__main__':sys.exit(instructions())
