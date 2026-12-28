"""Search for stable assignments with prefix-specific caps. This script proposes witnesses."""
from names import first, get, graph, need
from itertools import combinations
def greedy(edges):
    marks=dict(first)
    for i in range(8,102):
        avoid={marks[j]for j in edges[i]if j in marks}
        marks[i]=next(k for k in range(i)if k not in avoid)
    return marks
def clique(edges,limit):
    """Exact max clique on a prefix, high-degree candidates first."""
    best=[]
    def walk(ids,left):
        nonlocal best
        if len(ids)>len(best):best=ids
        while len(ids)+len(left)>len(best):
            v=max(left,key=lambda j:(len(edges[j]&left),-j))
            left.remove(v)
            walk(ids+[v],left&edges[v])
    walk([],set(range(1,limit+1)))
    return sorted(best)

def assign(edges,caps,init,limit=101,work=100000):
    marks=dict(init)
    if any(v>=caps[k]or any(marks.get(j)==v for j in edges[k]) for k,v in marks.items()):return None,0
    cells={k:set(range(caps[k])) for k in range(1,limit+1)}
    visits=0
    def step():
        nonlocal visits
        visits+=1
        if visits>work:raise RuntimeError('node limit')
        free=cells.keys()-marks.keys()
        if not free:return marks.copy()
        cand={k:cells[k]-{marks[j]for j in edges[k]&marks.keys()} for k in free}
        j=min(free,key=lambda k:(len(cand[k]),-len(edges[k]&free),k))
        fresh=set()
        for c in sorted(cand[j]):
            if c not in marks.values():
                profile=sum(c in cells[k] for k in free)
                if profile in fresh:continue
                fresh.add(profile)
            marks[j]=c
            result=step()
            if result:return result
            del marks[j]
        return None
    return step(),visits

def inspect():
    names=get()
    g=graph(names)
    past=greedy(g)
    print('First available',max(past.values())+1, list(past.values()))
    caps={}
    last=(None,None,None)
    for k in g:
        c=clique(g,k)
        caps[k]=max(2,len(c))
        p=(max(sum(i<=k for i in row)for row in names.values()),len(c),1+max(past[i]for i in range(1,k+1)))
        if p!=last:print(k,p,'clique',c)
        last=p
    for j in range(7,102):
        solution,n=assign(g,caps,first,j)
        if not solution:
            print('first dead end using clique caps',j,'steps',n)
            break
    else:print('stable solution for all',list(solution.values()))
    for pins in (first,{}):
        best=None
        for j in range(7,102):
            lim=caps[j]
            while True:
                solution,n=assign(g,dict.fromkeys(g,lim),pins,j)
                if solution:break
                lim+=1
            if lim!=best:print('Separate',len(pins),j,lim)
            caps[j]=lim if pins else caps[j]
            best=lim
        solution,n=assign(g,caps,pins)
        print('joint',len(pins),n,list(solution.values())if solution else 'none')
if __name__=='__main__':inspect()
