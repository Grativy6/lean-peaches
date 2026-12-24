"""Classify the 423 page-only pairs at two explicit evidence boundaries.
Uses Python 3.11 and the standard library. Paths are lists of integer node IDs.
"""
from collections import defaultdict, deque, Counter
from graphlib import TopologicalSorter
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'data'
LAB = ROOT.parent/'examples/warning-lab'

def get(name):
    return json.loads((DATA/name).read_bytes())

def need(ok,why):
    if not ok:raise ValueError(why)

def walk(adj, starts):
    """Predecessors encode shortest paths and the full reachable closed set."""
    q=deque(sorted(starts))
    parent=dict.fromkeys(q)
    while q:
        u=q.popleft()
        for v in adj.get(u,()):
            if v not in parent:
                parent[v]=u
                q.append(v)
    return parent

def trace(parents, targets):
    hit=next((v for v in parents if v in targets),None)
    path=[]
    while hit is not None:
        path.append(hit)
        hit=parents[hit]
    return path[::-1]

def closed(adj, seeds, excluded, cut):
    s=set(cut)
    return (set(seeds)<=s and not s.intersection(excluded)
            and all(v in s for u in s for v in adj.get(u,())))

def ranked(nodes,links):
    rel={u:set() for u in nodes}
    for x,y in links:rel[y].add(x)
    return list(TopologicalSorter(rel).static_order())

def omitted_handoffs(old,pairs):
    """Cross-page links fixed. Allow arbitrary acyclic additions within a page.
    One transfer may use a single new local joint before an observed exit.
    This is the relation in PageGap.lean, including the identity case.
    """
    page=[x[0] for x in old['nodes']]
    blocks=defaultdict(set)
    adj=defaultdict(list)
    cross=defaultdict(list)
    actual={(x,y) for x,y,_ in old['links']}
    for i,k in enumerate(page):blocks[k].add(i)
    for u,v in sorted(actual):
        adj[u].append(v)
        if page[u]!=page[v]:cross[page[u]].append((u,v))
    order=ranked(range(len(page)),actual)
    page_order=ranked(blocks,[(page[a],page[b]) for a,b in actual if page[a]!=page[b]])
    rank={p:i for i,p in enumerate(page_order)}
    need(all(page[x]==page[y] or rank[page[x]]<rank[page[y]] for x,y in actual),'page cycle')
    # For entry x and exit y, a pre-existing y -> ... -> x bars adding x -> y.
    # In a ranked graph a return on this page must stay on this page.
    pred=defaultdict(set)
    for u in order:
        for v in adj[u]:
            if page[u]==page[v]:
                pred[v].update(pred[u])
                pred[v].add(u)
    # Keep arrival states separate. Never transitively close hypothetical
    # intra-page additions before looking for a route.
    plans={}; rejected={}; cuts={}; oldcuts={}
    for a in sorted(set(x for x,_ in pairs)):
        targets=[b for x,b in pairs if x==a]
        base=walk(adj,blocks[a])
        oldcuts[str(a)]=sorted(base)
        need(closed(adj,blocks[a],set().union(*(blocks[b] for b in targets)),base),'old barrier')
        todo=deque(sorted(blocks[a]))
        reached=dict.fromkeys(todo)
        while todo:
            x=todo.popleft()
            for y,z in cross[page[x]]:
                if z not in reached and y not in pred[x]:
                    reached[z]=(x,y)
                    todo.append(z)
        for b in targets:
            key=f'{a}-{b}'
            end=next((i for i in reached if page[i]==b),None)
            if end is None:
                # Verify a closed set on all transfers, including those
                # with no proposed new arrow. Use independent graph searches.
                cuts[str(a)]=sorted(reached)
                rejects={}
                for x in reached:
                    for y,z in cross[page[x]]:
                        if z in reached:continue
                        need(x!=y,'identity is allowed')
                        if (y,x) not in rejects:
                            witness=trace(walk(adj,[y]),{x})
                            need(len(witness)>1,'no return path')
                            rejects[y,x]=witness
                rejected[key]={'cut':str(a),'returns':list(rejects.values())}
                continue
            rev=[]
            while reached[end] is not None:
                x,y=reached[end];rev.append([x,y,end]);end=x
            steps=rev[::-1]
            extra=[(x,y)for x,y,z in steps if x!=y and (x,y)not in actual]
            # Check the proposed batch together with all observed edges.
            need(extra and all(page[u]==page[v] for u,v in extra),'unexpected handoff')
            need(all((y,z) in actual for x,y,z in steps),'absent crossing')
            edited=actual.union(extra)
            # The rank check reduces cycle testing to changed pages.
            for u,v in extra:
                need(u not in walk(adj,[v]),'cycle')
            need(len({page[x]for x,y in extra})==len(extra),'same page twice')
            route=[steps[0][0]]
            for x,y,z in steps:
                need(route[-1]==x,'broken route')
                if x!=y:route.append(y)
                route.append(z)
            need(page[route[0]]==a and page[route[-1]]==b and
                 all(uv in edited for uv in zip(route,route[1:])),'bad completion')
            plans[key]={'path':route,'insert':list(map(list,extra))}
    return {'pageOrder':page_order,'baselineCuts':oldcuts,'transferCuts':cuts,
            'blocked':rejected,'mixed':plans}

def bodies(z,old,pairs):
    """Fix both endpoint rosters. Search real observed values, no imagined edges.
    Look backwards from consumers to all inputs. Failed searches yield cuts.
    """
    files=z['files'];nodes=z['nodes']
    bykey=defaultdict(set)
    for i,(f,name,kind,refs) in enumerate(nodes):
        need(all(0<=n<i for n in refs),('non-topological',i))
        bykey[files[f],name].add(i)
    batches=get('assignments.json')
    need(set(batches)==set(z['seeds']),'different receipt inventory')
    named=set()
    provenance=defaultdict(set)
    for receipt,idx in z['seeds'].items():
        doc=json.loads((LAB/receipt).read_bytes())
        need(set(nodes[k][1] for k in idx)==set(doc['axioms']),receipt)
        for k in idx:
            f,n,_,_=nodes[k]
            named.update(bykey[files[f],n])
            if batches[receipt] is not None:provenance[k].add(batches[receipt])
    inputs=defaultdict(set)
    outputs=defaultdict(set)
    # The starting result is identified by its original file and name.
    # The destination body must come from a target batch assigned there.
    for i,name,f,line in old['nodes']:
        variants=bykey[f,name]
        observed={v for v in variants if i in provenance[v]}
        need(observed,('no pinned target',i,f,name))
        inputs[i].update(variants);outputs[i].update(observed)
    for u,v,k in old['links']:
        a,b=old['nodes'][u],old['nodes'][v]
        ctx=old['records'][k]
        need(any(i in z['seeds'][ctx] and bykey[a[2],a[1]].intersection(nodes[i][3])
                 for i in bykey[b[2],b[1]]),('disappeared',u,v,ctx))
    back={i:ns for i,(_,_,_,ns) in enumerate(nodes)}
    need(all(0<=u<len(nodes) for ns in back.values()for u in ns),'endpoint outside graph')
    def solve(allowed):
        return {i:tuple(n for n in ns if n in allowed)for i,ns in back.items()if i in allowed}
    targets=solve(named)
    proofs=solve({i for i,r in enumerate(nodes) if r[2]=='theorem'})
    cuts={};res={};counter=Counter()
    for b in sorted(set(y for _,y in pairs)):
        start=outputs[b]
        searches=[(name,g,walk(g,start)) for name,g in
                  [('recorded',targets),('helper',proofs),('value',back)]]
        for a,y in pairs:
            if y!=b:continue
            key=f'{a}-{b}'
            for label,g,parents in searches:
                path=trace(parents,inputs[a])[::-1]
                if path:
                    need(path[0]in inputs[a] and path[-1]in outputs[b] and
                         all(u in g[v] for u,v in zip(path,path[1:])),'incorrect body path')
                    counter[label]+=1
                    where=next(r for r,idx in z['seeds'].items() if batches[r]==b and path[-1] in idx)
                    res[key]={'status':label,'path':path,'receipt':where}
                    break
            else:
                need(closed(back,start,inputs[a],parents),'a reference crosses the cut')
                cuts[str(b)]=sorted(parents)
                res[key]={'status':'cut','cut':str(b)}
                counter['cut']+=1
    return {'cases':res,'cuts':cuts,'totals':dict(counter),
            'inputs':{str(i):sorted(ids) for i,ids in inputs.items()},
            'outputs':{str(i):sorted(ids) for i,ids in outputs.items()}}

def compute():
    old=get('declarations.json')
    pairs=get('pairs.json')['pageOnly']
    need(len(pairs)==len(set(map(tuple,pairs)))==423,'baseline edition')
    hypothetical=omitted_handoffs(old,pairs)
    inspected=bodies(get('bodies.json'),old,pairs)
    need(set(hypothetical['blocked'])|set(hypothetical['mixed'])==set(inspected['cases']),'coverage')
    return {'version':'handoffs/1','hypothetical':hypothetical,'inspected':inspected}

if __name__=='__main__':
    table=compute()
    need(table==get('gaps.json'),'gap receipts changed')
    print('PASS',len(table['hypothetical']['mixed']),'mixed,',
          len(table['hypothetical']['blocked']),'blocked with fixed crossings')
    print('Pinned local bodies',table['inspected']['totals'])
