"""Reconstruct a permutation from a retained plan and a separate capture. No recovery key is read."""
from itertools import permutations
from math import factorial,prod
from collections import Counter
from pathlib import Path
import argparse,sys,json
from wirecheck import read,need,pack,here,inventory,sha
MODES=('named','shuffled','totals')
def parse(f):
    def fields(rows):
        obj=dict(rows)
        need(len(obj)==len(rows),'duplicate field')
        return obj
    with f.open('rb')as inp:b=inp.read(8193)
    need(len(b)<=8192,'large record')
    return json.loads(b.decode('utf8'),object_pairs_hook=fields)
def mask_ok(m):return type(m)is int and 0<=m<2048 and m.bit_count()==5
def profile(rows,mode):
    if mode=='totals':return [sum(r>>i&1 for r in rows)for i in range(11)]
    return [sum(1<<j for j,m in enumerate(rows)if m>>i&1)for i in range(11)]
def plan(key,mode):
    return dict(format='wire-plan/1',send=read(here/'plans.json')[key],view=mode)
def solve(ask,capture):
    need(type(ask)is dict and set(ask)=={'format','send','view'}and ask['format']=='wire-plan/1','plan format')
    mode=ask['view'];w=ask['send']
    need(mode in MODES and type(w)is list and 1<=len(w)<=52 and all(map(mask_ok,w))and len(set(w))==len(w),'distinct five-wire patterns')
    need(mode!='shuffled'or len(w)<=5,'shuffled replay supports up to five rows')
    need(type(capture)is dict and set(capture)=={'format','measurements'}and capture['format']=='wire-capture/1','capture format')
    values=capture['measurements'];need(type(values)is list,'values')
    if mode=='totals':
        need(len(values)==11 and all(type(t)is int and 0<=t<=len(w) for t in values),'eleven totals')
    else:
        need(len(values)==len(w)and all(type(x)is int and 0<=x<2048 for x in values),'eleven-bit rows')
    target=profile(w,mode)
    buckets={a:[i+1 for i,x in enumerate(target)if x==a]for a in sorted(set(target))}
    ways=prod(factorial(len(t))for t in buckets.values())
    survive=0;possible=[set()for _ in range(11)]
    for order in permutations(range(len(w)))if mode=='shuffled'else[tuple(range(len(w)))]:
        obs=values if mode=='totals'else profile([values[j]for j in order],mode)
        if Counter(obs)!=Counter(target):continue
        survive+=1
        for seq,v in zip(possible,obs,strict=True):seq.update(buckets[v])
    # A wiring fixes its row alignment because the original rows are all distinct.
    total=ways*survive
    return dict(format='wire-reading/1',plan=ask,capture=capture,solutions=total,
         verdict='impossible'if not total else'unique'if total==1 else'open',
         possible=[sorted(s)for s in possible],alignments=survive,perAlignment=ways)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('asked',type=Path);p.add_argument('received',type=Path);p.add_argument('--compare',type=Path)
    args=p.parse_args()
    try:
        result=solve(parse(args.asked),parse(args.received))
        if args.compare:
            need(pack(parse(args.compare))==pack(result),'changed handoff')
        print(pack(result));return 0 if result['verdict']=='unique'else 1
    except (ValueError,RecursionError,OSError)as e:
        print(pack(dict(verdict='invalid',reason=str(e))));return 2
if __name__=='__main__':sys.exit(main())
