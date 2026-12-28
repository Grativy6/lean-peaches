"""Return one cheapest set of full records for each declared verdict.
No remote calls. Record contents and source names can be sensitive.
"""
import argparse
import json
from collections import defaultdict,deque
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'reader'))
import corroboration as original


def walk(a,parents):
    """Keep the first shortest path to each name."""
    d={a:0}
    previous={a:None}
    todo=deque([a])
    while todo:
        x=todo.popleft()
        for y in parents.get(x,()):
            if y not in d:
                d[y]=d[x]+1
                previous[y]=x
                todo.append(y)
    return d,previous


def finished(parents,roots):
    """Start at explicit roots. Admit a record once all parents are admitted."""
    complete=set(roots)
    remain={x:len(ps) for x,ps in parents.items()}
    back=defaultdict(list)
    for x,ps in parents.items():
        for y in ps:back[y].append(x)
    todo=deque(roots)
    while todo:
        for x in back[todo.popleft()]:
            remain[x]-=1
            if remain[x]==0:
                complete.add(x)
                todo.append(x)
    return complete


def chain(previous,x):
    """Include the named endpoint in the display. It is free at a meeting."""
    path=[]
    while x is not None:
        path.append(x)
        x=previous[x]
    return path[::-1]


def calculate(c):
    # The public entry uses original.board below for schema checks.
    graph=c['parents']
    x,p=walk('A',graph)
    y,q=walk('B',graph)
    closed=finished(graph,c['roots'])
    same=c['A']==c['B']
    meeting=x.keys() & y.keys()
    result='no' if not same or meeting else 'yes' if {'A','B'}<=closed else 'open'
    common=None
    paths=[]
    if not same:
        used=[]
    elif meeting:
        common=min(meeting,key=lambda z:(x[z]+y[z],z))
        paths=[chain(t,common) for t in (p,q)]
        used=paths[0][:-1]+paths[1][:-1]
        if len(used)!=len(set(used)):
            raise AssertionError('The paths could have stopped sooner')
    else:
        used=sorted(x.keys()|y.keys())
    receipt=[]
    roots=set(c['roots'])
    for name in used:
        kind='root' if name in roots else 'via' if name in graph else 'gap'
        record={'name':name,'kind':kind}
        if kind=='via':record['parents']=list(graph[name])
        receipt.append(record)
    return dict(id=c['id'],second=result,cost=len(used),records=receipt,meeting=common,paths=paths)


def inspect(data):
    baseline=original.board(data)
    cases=[calculate(c) for c in data['cases']]
    for row,expected in zip(cases,baseline['states'],strict=True):
        if row['second']!=expected['answers']['second']:raise ValueError('Readers disagree')
    return {'question':data['question'],'cases':cases}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',nargs='?',default=str(ROOT/'original/reports.json'))
    args=parser.parse_args()
    try:print(json.dumps(inspect(original.load(args.file)),indent=2,ensure_ascii=False))
    except (ValueError,RecursionError,OSError) as error:parser.error(str(error))
