"""Exact class measures of losses at depths 0 through 71.

The bit classes are arithmetic progressions. Their dyadic weights apply
to both full periods and natural density for each finite union. Later
events are separate. Coefficient claims are checked by parity_check.py.
"""
from collections import Counter,defaultdict
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys,json

from parity import partition,ARCHIVE
from parity_check import check_row,require
import shallow

HERE=Path(__file__).resolve().parent
RECORD=ARCHIVE.parent/"frequency-verified/frequency.json"
SEED=10
STOP=72


def span(k,e,width):
    """Reverse e bits so the class fills one interval."""
    start=0
    for j in range(e):
        start=start*2+((k>>j)&1)
    return start<<(width-e),(start+1)<<(width-e)


def cover(rows,b=0,e=0):
    width=max(t[1] for t in rows)
    cursor,end=span(b,e,width)
    for u,v in sorted(span(k,f,width) for k,f,*_ in rows):
        require(u==cursor and u<v,("gap or overlap",b,e,u,v,cursor))
        cursor=v
    require(cursor==end,"incomplete cover")


def distribution(rows):
    width=max((f for b,f,*_ in rows),default=0)
    changes=Counter()
    for b,f,*_ in rows:
        x,y=span(b,f,width)
        changes[x]+=1
        changes[y]-=1
    changes[0]+=0
    changes[1<<width]+=0
    n=pos=0
    counts=Counter()
    for p,c in sorted(changes.items()):
        if p>pos:
            counts[n]+=p-pos
        n+=c
        pos=p
    require(n==0 and min(counts)>=0 and sum(counts.values())==1<<width,"bad histogram")
    return {str(i):str(Fraction(counts[i],1<<width)) for i in sorted(counts)}


def mass(rows):
    return 1-Fraction(distribution(rows)["0"])


def first_shared(rows):
    shared=[]
    prior=defaultdict(list)
    for b,e,a,d in sorted(rows,key=lambda r:r[1]):
        for f in range(e+1):
            for x,y in prior[b%(1<<f),f]:
                require((a,d)!=(x,y),"same split twice")
                shared.append((b,e,a,d,x,y))
        prior[b,e].append((a,d))
    return sorted(map(list,shared))


def census():
    stats=Counter()
    trail=sha256()
    def split(a,d,b=0,e=0):
        rows=list(partition(a,d,b,e))
        cover(rows,b,e)
        stats["partitions"]+=1
        for v,t,order,L in rows:
            require(t>=e and v%(1<<e)==b and L<=3,"bad label")
            tag=check_row(a,d,v,t,order,L)
            stats["checks"+str(tag)]+=1
        trail.update(f"{a},{d},{b},{e}={rows}\n".encode())
        return rows
    shallow_record=shallow.run()
    require(all(n==0 for d,c,n in shallow_record['counts']),"unexpected small loss")
    frontier=[]
    losses=[]
    levels=[]
    for d in range(6,STOP):
        if d<=SEED:
            frontier=[(a,b,e,L) for a in range(1<<d) for b,e,_,L in split(a,d) if L>=2]
        new=set()
        hits=[]
        for a,b,e,L in sorted(frontier):
            if L==2 and a>STOP*a.bit_count():
                continue
            for u,f,_,left in split(a,d+1,b,e):
                if left>=2 and d>=SEED:
                    new.add((a,u,f,left))
                if L==2 and left>0:
                    continue
                right=a+(1<<d)
                for v,g,_,other in split(right,d+1,u,f):
                    require(other>0,"right child zero")
                    drop=1+L-left-other
                    require(drop in (0,2),("loss",a,d,v,g,L,left,other))
                    if drop:
                        hits.append([v,g,a,d])
                    if other==3 and d>=SEED:
                        new.add((right,v,g,other))
        frontier=sorted(new)
        losses.extend(hits)
        u=mass(losses)
        levels.append([d,len(hits),str(u)])
        if d in (7,10,20,30,40,50,60,71):
            print("depth",d,"classes",len(losses),"covered",float(u),flush=True)
    triples=sorted((a,b,e) for a,b,e,L in frontier if L==3)
    saved=json.loads((ARCHIVE/"parity-classes.json").read_bytes())
    require(triples==sorted((a,b,e) for a,b,e,m,L in saved['frontier']),"checkpoint mismatch")
    active=[[b,e,a] for a,b,e in triples]
    cases=first_shared(losses)
    added=mass(losses+active)-mass(losses)
    original={}
    for line in (ARCHIVE.parent/"losses.txt").read_text().splitlines():
        k,a,d,*_=map(int,line.split())
        original.setdefault(k,[]).append([a,d])
    for k in range(2,2049):
        found=[[a,d] for b,e,a,d in losses if k%(1<<e)==b]
        require(sorted(found)==sorted(original.get(k,[])),("early mismatch",k))
    data=dict(through=STOP-1,stats=dict(stats),trace=trail.hexdigest(),
              columns=["remainder","bits","address","depth"],losses=losses,
              levels=levels,by_pairs=distribution(losses),any=str(mass(losses)),
              first_overlaps=cases[:8],overlaps=len(cases),triple_count=len(active),
              triple_mass=str(mass(active)),triple_uncovered=str(added),
              hashes={p.name:sha256(p.read_bytes()).hexdigest()
                  for p in [Path(__file__),HERE/'parity.py',HERE/'parity_check.py',
                            HERE/'shallow.py',ARCHIVE/'parity-classes.json',ARCHIVE.parent/'losses.txt']})
    return data


if __name__=="__main__":
    result=census()
    if sys.argv[1:]==["--record"]:
        with RECORD.open("x") as out:
            out.write(json.dumps(result,separators=(',',':'))+'\n')
    else:
        require(sys.argv[1:]==[] and result==json.loads(RECORD.read_bytes()),"changed report")
    print("Pair histogram",result["by_pairs"])
    print("First joint losses",result["first_overlaps"][:2],"remaining triples",result["triple_uncovered"])
