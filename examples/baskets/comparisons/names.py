"""Read the primary header ledger. Greedy colorings are witnesses only."""
from pathlib import Path
from collections import defaultdict,Counter
from hashlib import sha256
from itertools import combinations
import json,re
base=Path(__file__).resolve().parent
kit=base.parent
def need(condition,msg):
    if not condition:raise ValueError(msg)
def crosswalk():
    path=base/'ledger.json'
    if not path.exists():path=kit.parents[1]/'receipt-archives/2026-12-25-pear-workshop/gen2-at-101/ledger.json'
    data=json.loads(path.read_bytes())
    terms=data['forward']
    need([r['b']for r in terms]==list(range(1,102)),'B01–B101')
    need(len(set(r['module'] for r in terms))==len(terms),'repeated module')
    return terms

def files():
    for t in crosswalk():
        path=kit/t['folder']/'common'/(t['module']+'.terms')
        raw=path.read_bytes()
        need(sha256(raw).hexdigest()==t['files'][2],path)
        yield t,raw.decode('utf8')
def get():
    labels=defaultdict(list)
    for row,text in files():
        hits=[]
        for s in text.splitlines():
            if s.startswith('@@'):
                need(re.fullmatch(r'@@ [a-zA-Z0-9_]+',s),[row['folder'],s])
                if s.endswith('Law'):hits.append(s[3:])
        need(len(hits)==len(set(hits)),row['module'])
        for key in hits:labels[key].append(row['b'])
    return dict(sorted(labels.items()))

def graph(names):
    graph={t['b']:set()for t in crosswalk()}
    for owners in names.values():
        for x,y in combinations(owners,2):graph[x].add(y);graph[y].add(x)
    return graph
first=dict(enumerate(map(int,'1110020'),1))
def color(names,prior):
    rivals=graph(names)
    marks=dict(prior)
    while len(marks)<len(rivals):
        left=set(rivals)-marks.keys()
        avoid={i:{marks[j]for j in rivals[i]if j in marks} for i in left}
        key=max(left,key=lambda i:(len(avoid[i]),len(rivals[i]),-i))
        marks[key]=next(k for k in range(102)if k not in avoid[key])
    need(all(len({marks[i]for i in own})==len(own) for own in names.values()),'invalid colors')
    return dict(sorted(marks.items()))

def review():
    names=get()
    details=crosswalk()
    print('Modules without Law',[(r['b'],r['folder'])for r in details if not any(r['b'] in ids for ids in names.values())])
    for limit in (7,8,44,101):
        table={k:[i for i in ids if i<=limit] for k,ids in names.items() if min(ids)<=limit}
        print('B01 to',limit,len(table),'short names',sum(map(len,table.values())),'qualified',
              Counter(map(len,table.values())).most_common())
        print('Largest labels',sorted(table.items(),key=lambda kv:-len(kv[1]))[:4])
        print('Edges',sum(map(len,graph(table).values()))//2)
        for fixed in ({},first):
            sol=color(table,fixed)
            print('Valid assignment',len(set(sol.values())),'pinned',len(fixed),list(sol.values())[:limit])
    for i in range(8,102):
        h=[(key,rows)for key,rows in names.items() if i in rows and min(rows)<8]
        if h:
            print('First repeated header outside seven',i,h[:6])
            break
if __name__=='__main__':review()
