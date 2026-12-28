"""Check small two-envelope deliveries under a supplied rule. No network, no writes."""
import sys, json
from pathlib import Path
from functools import lru_cache
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'the-lost-slip'))
from lostmail import parse,encode,need,shapes,slips,suggestions,compare_report
DOOR='- 2,2,2,3,5,5,8,8,9'
RULES=('plain','slips','fives','chains','pooled','named')
def alphabet():
    yield 'plain','-'
    for mode in RULES[1:]:
        for flags in ('00','01','10','11')if mode=='named'else('0','1'):
            yield mode,flags
def canonical(ns):
    return tuple(sorted(3 if x in (5,7)else x for x in ns))
def length(ns):
    return sum(x if x%2==0 else (x+1)//2 for x in ns)
def inventory():return sorted(shapes(25),key=lambda ns:(length(ns),ns))
def wires(ns,mode):
    s=str(length(ns)%2);v=str(ns.count(5)%2)
    if mode=='plain':return ['-']
    if mode=='slips':return [s]
    if mode=='fives':return [v]
    if mode=='chains':return [str(len(ns)%2)]
    if mode=='pooled':return sorted({s,v})
    if mode=='named':return ['0'+s,'1'+v]
    raise ValueError('unknown rule')
def judge(rows):
    if not rows:return 'outside'
    if rows[0]['total']>1:return 'hold'
    if len(rows)>1:return 'conflict'
    return 'file'
@lru_cache(maxsize=1024)
def data_only(pair):
    return suggestions(pair,2)
def examine(pair,mode,flags):
    need((mode,flags)in alphabet(),'wrong flag format or rule')
    rows=[]
    for ns,truth,edits in data_only(pair):
        scores=[(len(edits)+sum(a!=b for a,b in zip(w,flags,strict=True)),w)for w in wires(ns,mode)]
        cost=min(q for q,w in scores)
        if cost<=2:
            rows.append(dict(lengths=ns,edits=len(edits),total=cost,
                        closest=sorted(w for q,w in scores if q==cost)))
    rows.sort(key=lambda r:(r['total'],r['lengths']))
    return dict(format='before-the-mail/1',rule=mode,wire=flags,received=pair,
                verdict=judge(rows),candidates=rows)
def compact(obj):
    return ' '.join([obj['verdict']]+[','.join(map(str,v['lengths']))+':'+str(v['edits'])+
        ':'+str(v['total'])+':'+','.join(v['closest'])for v in obj['candidates']])
def run():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('A');p.add_argument('B');p.add_argument('rule',choices=RULES);p.add_argument('wire')
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    try:
        obj=examine(parse(a.A+' '+a.B),a.rule,a.wire)
        if a.compare is not None:compare_report(a.compare,obj)
    except (ValueError,OSError,RecursionError)as e:
        print(json.dumps(dict(verdict='invalid',reason=str(e))))
        return 2
    print(json.dumps(obj,indent=2))
    return int(obj['verdict']!='file')
if __name__=='__main__':raise SystemExit(run())
