"""Four links. Upgrade a whole-source, all-clock record to independent
per-turn exclusions with all clocks. Costs m²(m+2) worst-case labels.
A digit m+1 means yes whenever eligible. No author is reconstructed.
"""
from turns import Line, raw_table, canonical
from itertools import product

L=Line(4)
slots={edge:i for i,edge in enumerate(L.edges)}
triples=[(0,3),(1,4)]


def old_views(table,m):
    return tuple(L.essential(sum(1<<j for j,v in enumerate(table) if v and v!=name))
                 for name in range(1,m+1))


def short(views):
    m=len(views)
    if m<2:raise ValueError("roster too short")
    table=[0]*10
    for edge,index in slots.items():
        if edge[1]-edge[0]>2:continue
        missing=[name for name,v in enumerate(views,1) if not v>>index&1]
        if len(missing)==m:table[index]=0
        elif len(missing)==1:table[index]=missing[0]
        elif not missing:table[index]=m+1
        else:raise ValueError("unreachable short turn")
    return table


def options(edge,table,views):
    m=len(views)
    i,j=edge
    for leg in ((i,i+1),(i,i+2),(i+1,j),(i+2,j)):
        state=table[slots[leg]]
        if state==m+1:continue
        lost=state or 1
        if views[lost-1]&L.bit[edge]:
            return [name for name in range(1,m+2) if name!=lost]
        return [0,lost]
    return [m+1]


def encode(logs):
    m=len(logs)
    table=canonical(L,m,raw_table(L,logs),clocks=True)
    views=old_views(table,m)
    before=short(views)
    digits=[options(e,before,views).index(table[slots[e]]) for e in triples]
    return (m*digits[0]+digits[1])*(m+2)+table[slots[0,4]]


def decode(views,label):
    m=len(views)
    if not 0<=label<m*m*(m+2):raise ValueError("outside book")
    table=short(views)
    code,table[slots[0,4]]=divmod(label,m+2)
    for e,i in zip(triples,divmod(code,m)):
        choices=options(e,table,views)
        if i>=len(choices):raise ValueError("unused digit")
        table[slots[e]]=choices[i]
    answer=tuple(table)
    if canonical(L,m,answer,clocks=True)!=answer or old_views(answer,m)!=views:
        raise ValueError("incompatible response")
    return answer


def family(m):
    """All logs of a single worst old pair of reports. Two permanent
    shortcuts are at 2–3 and 3–4. Every person supplies the permanent turns.
    """
    for x,y,z in product([k for k in range(1,m+2) if k!=2],
                         [k for k in range(1,m+2) if k!=1],range(m+2)):
        table=(m+1,2,x,z,1,m+1,y,2,m+1,1)
        logs=tuple(sum(1<<k for k,w in enumerate(table) if w in (name,m+1))
                   for name in range(1,m+1))
        yield logs,table


if __name__=="__main__":
    for m in range(2,9):
        sole=set()
        labels=set()
        for logs,table in family(m):
            views=old_views(table,m)
            sole.add((views,canonical(L,m,table)))
            code=encode(logs)
            assert decode(views,code)==table
            labels.add(code)
        assert len(sole)==1 and labels==set(range(m*m*(m+2)))
        print("roster",m,"one pair of old reports, labels",len(labels),"bits",(len(labels)-1).bit_length())
        if m==3:
            views,summary=sole.pop()
            print("three views",views,"nominal key",sum(w*(5**i) for i,w in enumerate(summary)))
