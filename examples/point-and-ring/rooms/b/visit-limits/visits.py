"""Worst-case question cost for a finite sequence of host limits.

Each question proposes two nonnegative allowances. Every answer uses the
same original hidden split. The planner never needs that hidden split.
"""
from functools import lru_cache
from bisect import bisect_right
from pathlib import Path
from typing import NamedTuple
from argparse import ArgumentParser

from importlib.util import spec_from_file_location,module_from_spec

HERE=Path(__file__).resolve().parent
spec=spec_from_file_location("room_b_queries",HERE.parent/"batch-questions"/"plan.py")
queries=module_from_spec(spec)
spec.loader.exec_module(queries)
groups,shape,cutoff=queries.groups,queries.shape,queries.cutoff
single,proposal,reply=queries.single,queries.proposal,queries.reply


@lru_cache(None)
def partitions(k,n,hi):
    """Positive parts only. Fill remaining bins with zeros."""
    if k==0:
        return ((),)
    if n==0:
        return ()
    return tuple((v,)+tail for v in range(1,min(k,hi)+1)
                 for tail in partitions(k-v,n-1,v))


@lru_cache(None)
def capacity(h,k,limits,q):
    """Maximum number of positions in at most k runs. Return a witness choice."""
    if q<=0 or not limits:
        return 1,0,()
    rest=limits[1:]
    best=capacity(h,k,rest,q)[0],0,()  # skip this visit
    for p in range(1,min(limits[0],q)+1):
        a=capacity(h,1,rest,q-p)[0]
        if p*a<h and k==1:
            size=(p+1)*a
            if size>best[0]:
                best=size,p,()
            continue
        for parts in partitions(k,min(k,2*p),k):
            if p*a<h and len(parts)<2:
                continue
            size=(2*p-len(parts))*a+sum(capacity(h,j+1,rest,q-p)[0] for j in parts)
            if size>best[0]:
                best=size,p,parts
    return best


def price(m,h,limits):
    """Return None when all schedules exceed a limit. One position needs zero."""
    limits=tuple(c for c in limits if c)
    if m<=1:
        return 0
    log=(m-1).bit_length()
    if len(limits)>=log:
        return log
    for q in range(log,min(m-1,sum(limits))+1):
        if capacity(h,1,limits,q)[0]>=m:
            return q
    return None


class Layout(NamedTuple):
    size:int
    gaps:tuple       # ranks needing at least h unoccupied positions before them
    cuts:tuple       # (l,r) means cut twice, (l,None) once
    boundaries:tuple # where the recursive answer class changes
    children:tuple   # the cyclic layout shares child zero across both ends


LEAF=Layout(1,(),(),(),())


@lru_cache(None)
def build(h,k,limits,q):
    n,p,parts=capacity(h,k,limits,q)
    if n==1:
        return LEAF
    rest=limits[1:]
    if p==0:
        child=build(h,k,rest,q)
        return Layout(n,child.gaps,(),(),(child,))
    first=build(h,1,rest,q-p)
    a=first.size
    if not parts:
        assert k==1 and p*a<h and n==(p+1)*a
        boundaries=tuple(i*a for i in range(1,p+1))
        return Layout(n,(),tuple((i,None) for i in boundaries),boundaries,(first,)*(p+1))
    if a==1:
        # No more useful visits. Pair all but the central cut.
        assert n==2*p
        gaps=(p,) if p<h else ()
        cuts=tuple((j,j+p) for j in range(1,p))+((p,None),)
        return Layout(n,gaps,cuts,tuple(range(1,n)),(LEAF,)*n)
    # Allocate the first two nonzero parts to opposite arcs of the circle.
    slots=[0,p]+[i for i in range(1,2*p) if i!=p]
    labels=[first]*(2*p)
    for i,j in zip(slots,parts):
        labels[i]=build(h,j+1,rest,q-p)
    assert sum(x.size for x in labels)==n
    shared=labels[0]
    join=shared.gaps[0] if shared.gaps else 1
    assert 0<join<shared.size
    # The outer group starts at the left edge, reappearing at the right
    # across one of its own gaps. The relative order inside it is preserved.
    gaps=[z+(n-shared.size) for z in shared.gaps if z>join]
    boundaries=[join]
    for i,child in enumerate(labels[1:],1):
        start=boundaries[-1]
        internal=child.gaps
        if i==p and p*a<h and not internal:
            assert child.size>=2
            internal=(1,)
        gaps.extend(start+z for z in internal)
        boundaries.append(start+child.size)
    assert boundaries[-1]==n-shared.size+join
    cuts=tuple((boundaries[i],boundaries[i+p]) for i in range(p))
    assert len(gaps)<k
    return Layout(n,tuple(sorted(gaps)),cuts,tuple(boundaries),tuple(labels))


def plan_for(b,t,limits):
    if min(b,t,*limits)<0:
        raise ValueError("negative input")
    m,h=shape(b,t)
    cost=price(m,h,limits)
    if cost is None:
        return None,None
    # With enough visits, a single median cut per visit is optimal.
    active=0
    chosen=[]
    for v in limits:
        if active==cost:
            break
        active+=int(v>0)
        chosen.append(min(v,cost))
    if active>=cost:
        chosen=[int(v>0) for v in chosen]
    return cost,build(h,1,tuple(chosen),cost)


def branch(b,t,node,xs,representatives):
    """Produce a legal batch and the decoder for all reachable reply words.
    xs is the current ordered list of class indices in the original log.
    """
    assert 1<len(xs)<=node.size and node.children
    _,h=shape(b,t)
    assert all(i>=len(xs) or xs[i]-xs[i-1]-1>=h for i in node.gaps)
    batch=[]
    for l,r in node.cuts:
        if l>=len(xs):
            continue
        if r is None or r>=len(xs):
            batch.append(single(b,t,h,xs[l]))
        else:
            left,right=xs[l-1]+1,xs[r]
            assert right-left>=h
            batch.append(proposal(b,t,left,right))
    words={}
    by_child={}
    for rank,i in enumerate(xs):
        word=tuple(reply(b,t,representatives[i],a) for a in batch)
        idx=bisect_right(node.boundaries,rank)%len(node.children)
        assert by_child.setdefault(idx,word)==word
        if word not in words:
            words[word]=(idx,[])
        assert words[word][0]==idx
        words[word][1].append(i)
    return batch,{w:(node.children[i],s) for w,(i,s) in words.items()}


def walk(b,t,limits,ask):
    """The callable ask accepts one menu and returns exactly that many bits."""
    cost,node=plan_for(b,t,limits)
    if cost is None:
        raise ValueError("No strategy fits these visits")
    blocks=groups(b,t)
    reps=[v[0] for v in blocks]
    xs=list(range(len(blocks)))
    used=0
    for width in limits:
        if len(xs)==1:
            break
        batch,choices=branch(b,t,node,xs,reps)
        assert len(batch)<=width
        used+=len(batch)
        word=tuple(ask(tuple(batch))) if batch else ()
        if any(type(bit) is not bool for bit in word) or word not in choices:
            raise ValueError("Incomplete or inconsistent replies")
        node,xs=choices[word]
    assert used<=cost and len(xs)==1
    return blocks[xs[0]]


def run(b,t,d,limits):
    cost,_=plan_for(b,t,limits)
    m,h=shape(b,t)
    print("bill",b,"cutoff",t,"classes",m,"spacing",h,"limits",limits,"worst cost",cost)
    if cost is None:
        print("The limits cannot separate all classes.")
        return
    def ask(batch):
        w=[reply(b,t,d,q) for q in batch]
        print("ask",batch,"reply","".join("Y" if a else "N" for a in w))
        return w
    ans=walk(b,t,limits,ask)
    print("remaining original turns",ans[0],"through",ans[-1])
    assert d in ans


if __name__=="__main__":
    a=ArgumentParser()
    a.add_argument("--bill",type=int,default=137)
    a.add_argument("--cap",default="1504")
    a.add_argument("--turn",type=int,default=30)
    a.add_argument("--limits",type=int,nargs="+",default=[2,2,2])
    args=a.parse_args()
    cap=None if args.cap=="none" else int(args.cap)
    if not 0<=2*args.turn<=args.bill or min(args.limits)<0 or cap is not None and cap<0:
        a.error("check the nonnegative inputs and compatible split")
    run(args.bill,cutoff(cap),args.turn,tuple(args.limits))
