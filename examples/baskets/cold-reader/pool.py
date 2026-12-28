"""Counterfactual storage audit. No model calls. Equal value per exact historical decision."""
from pathlib import Path
from itertools import combinations
import json
import relay, generate
ROOT=Path(__file__).resolve().parent

def need(t):
    return sorted(i for i,_,_ in relay.live(t,t['scope'])),sorted(i for i,_,_ in relay.live(t,relay.prior(t)))
def batch(b,rows):
    result=[]
    for t in b['batch']:
        now,old=need(t)
        full=generate.oracle(dict(t,scope=relay.prior(t)))[1:]
        kept=rows['selection'][t['id']]
        visible=generate.oracle(dict(t,scope=relay.prior(t),items=[item for item in t['items'] if item[0] in kept]))[1:]
        assert set(now) <= set(kept)
        assert (visible==full)==set(old).issubset(kept)
        result.append(dict(ticket=t['id'],scope=t['scope'],prior=relay.prior(t),now=now,old=old,kept=kept,
                           lost=sorted(set(old)-set(kept)),before=full,after=visible,items=t['items'],
                           kind=t['kind'],path=t['path'],scores=t['scores']))
    return result
def plans(block):
    # The two revision scopes are disjoint. Every ID counts as one slot, with no recoding.
    # Keep current evidence. Then finish as many old packets as possible.
    n=len(block);current=sum(len(t['now']) for t in block)
    previous=[(len(t['old']),t['ticket'])for t in block]
    order=sorted(previous)
    total=current+sum(k for k,_ in order)
    # Independent ceiling via all 2^12 subsets of prior tickets.
    costs=[sum(k for k,_ in choices) for r in range(n+1) for choices in combinations(previous,r)]
    exact_costs=[min(sum(k for k,_ in choices) for choices in combinations(previous,r)) for r in range(n+1)]
    assert len(costs)==2**n
    menu=[]
    for limit in range(current,total+1):
        left=limit-current;keepers=[]
        for k,t in order:
            if left>=k:keepers.append(t);left-=k
        optimum=max(r for r,c in enumerate(exact_costs)if c+current<=limit)
        assert optimum==len(keepers)
        menu.append(dict(limit=limit,exact=n+len(keepers),remaining=left,prior=keepers))
    used=sum(len(t['kept'])for t in block)
    fixed=n+sum(not t['lost'] for t in block)
    assert fixed==n+sum(len(t['now'])+len(t['old'])<=3 for t in block)
    return dict(current=current,total=total,used=used,fixed=fixed,menu=menu)
def evaluate():
    result={}
    source=json.loads((ROOT/'cases.json').read_bytes())
    scored=json.loads((ROOT/'results/pilot02.json').read_bytes())
    for tag in ['B3','B4']:
        a,b=[j for j in scored.values() if j['block']==tag]
        assert a['selection']==b['selection']
        cases=batch(source[tag],a)
        p=plans(cases)
        assert p['fixed']==sum(r['end_to_end'] for r in a['rows'])
        result[tag]=dict(tickets=cases,**p)
    return result
def summarize(r):
    for key,block in r.items():
        print(key, 'current IDs',block['current'],'total need',block['total'],'used',block['used'],'fixed exact',block['fixed'])
        for d in block['menu']:
            if d['limit'] in {block['used'],36,block['total']}:
                print(key,'pooled',d['limit'],'exact',d['exact'],'unused',d['remaining'])
    print('PASS subset checks for each batch and every integer capacity from current through full coverage.')
    print('Scope: fixed references, current revision protected first, earlier reviews equally weighted. No link, metadata or privacy cost.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Keep checks enabled')
    r=evaluate()
    assert r==json.loads((ROOT/'results/storage.json').read_bytes())
    summarize(r)
