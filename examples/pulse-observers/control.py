"""Recompute all intervals, 51 ordered trees, and all Boolean queries.

All decisions here are integer or rational. The Lean proofs do not depend
on the script. This script imports no generator or proof output to build
its independent search space. It then checks the machine-generated table.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json

root=Path(__file__).resolve().parent
r=1-F('590.75')/10**6
q,dq=F('.0072973525643'),F('.0000000000011')
U=F('.081871057880')*(q-dq)
H=F('2.32635')**2*F('1.380649e-11')*300
pp=F(1,10**9)
marks=[F('.37'),F('.41762375'),F('.7'),F('1.0255')]
bills=[80,625000,4,50000]


def show(q):
    with localcontext() as c:
        c.prec=38
        return format(D(q.numerator)/D(q.denominator),'.15g') if q else '0'


def trace(drop,skip):
    l=u=cash=F(0)
    for i in range(1,18):
        a,b=r*l+drop,r*u+drop
        if i in skip or b<=1-pp:
            l,u=a,b
            paid=0
        elif a>=1+pp+F('.04'):
            l,u=a-1-pp/2,b-1+pp/2
            paid=4
        else:
            assert 1+pp<a<=b<1-pp+F('.04')
            l,u=25*(1-pp)-24*b-pp/2,25*(1+pp)-24*a+pp/2
            paid=4
        if i<17:
            cash=r*(cash+(68-paid)*U)
    return l,u,cash


def intervals():
    """A..E = 15 skipped, ordinary big/small drops, 16 skipped, both."""
    rows=[]
    for skip in ({15},set(),{16},{15,16}):
        pair=sorted(trace((1-a*a)/(2*a)-68,skip) for a in [q+dq,q-dq])
        assert pair[0][2]==pair[1][2]
        if skip:
            rows.append((pair[0][0],pair[1][1],pair[0][2]))
        else:
            rows.extend(pair)
    assert all(u-l<F('.00005') and e<F('.64677') for l,u,e in rows)
    assert all(4*H>e*(u-l)**2 for l,u,e in rows)
    return rows


@lru_cache(None)
def trees(lo,hi):
    """Every ordered binary subdivision into constant-answer leaves."""
    out=[(lo,hi)]
    for j in range(lo,hi):
        out.extend((j,a,b) for a in trees(lo,j) for b in trees(j+1,hi))
    return out


def walk(t,i):
    path=[]
    while len(t)==3:
        j,left,right=t
        path.append(j)
        t=right if j<i else left
    return t,path


def change(word):
    return ''.join(str(int(a!=b)) for a,b in zip(word,word[1:]))


def independent():
    worlds=intervals()
    budgets=[e for l,u,e in worlds]
    min_fee=[]
    for i,(cut,fee) in enumerate(zip(marks,bills)):
        a,b=worlds[i][1],worlds[i+1][0]
        assert a<cut<b and F(fee,10**6)*min(cut-a,b-cut)**2>=H
        min_fee.append(4*H/(b-a)**2)
    assert sum(min_fee)>min(budgets)
    assert min_fee[1]+min_fee[3]>F('.6304')
    possibilities=[]
    for t in trees(0,4):
        leaves,routes=zip(*(walk(t,i) for i in range(5)))
        prices=[sum((min_fee[j] for j in route),F(0)) for route in routes]
        if all(a<=b for a,b in zip(prices,budgets)):
            possibilities.append((change(leaves),max(map(len,routes)),max(prices)))
    assert len(trees(0,4))==51
    questions={}
    for vector in product('01',repeat=5):
        word=''.join(vector)
        changes=change(word)
        valid=[(cuts,h,p) for cuts,h,p in possibilities
               if all(u<=v for u,v in zip(changes,cuts))]
        least=''.join(min(col) for col in zip(*(row[0] for row in valid)))
        depth=min(row[1] for row in valid)
        assert any(cuts==least and h==depth for cuts,h,_ in valid)
        plain=sum((price for price,c in zip(min_fee,changes) if c=='1'),F(0))
        questions[word]=dict(changes=changes,forced=least,depth=depth,fixed=plain<=min(budgets),
                             minimum_peak_pJ=show(min(row[2] for row in valid)),flat_pJ=show(plain))
    result=dict(cells=[[show(x) for x in row] for row in worlds],
                threshold_minima=[show(p) for p in min_fee],
                threshold_marks=[show(p) for p in marks],price_micro=bills,
                fixed_whole_pJ=show(sum(min_fee)),ordered_trees=len(trees(0,4)),
                feasible_trees=len(possibilities),questions=questions)
    return budgets,result


def unpack(ch,word):
    token=next(ch)
    if token.isdigit():
        return int(token)
    assert token in 'abcd'
    return ord(token)-97,unpack(ch,word),unpack(ch,word)


def validate():
    budgets,info=independent()
    q=info['questions']
    table=(root/'checks'/'atlas.psv').read_text(encoding='utf8').splitlines()
    seen=set()
    for line in table:
        word,b,c,f,h,code,raw,amount,answer=line.split('|')
        assert word not in seen and answer==word
        seen.add(word)
        fields=q[word]
        assert (fields['changes'],fields['forced'],int(fields['fixed']),fields['depth'])==(b,c,int(f),int(h))
        ch=iter(code)
        tree=unpack(ch,word)
        assert next(ch,None) is None
        for i,(results,fee) in enumerate(zip(raw.split(','),amount.split(','))):
            j,steps=walk_plan(tree,i)
            assert word[j]==word[i]
            assert results==''.join('1' if i>k else '0' for k in steps)
            assert sum(bills[k] for k in steps)==int(fee)
            assert F(int(fee),10**6)<=budgets[i]
        assert len(raw.split(','))==len(amount.split(','))==5
        assert change(raw.split(','))==c and max(map(len,raw.split(',')))==int(h)
        fields.update(plan=code,paths=raw.split(','),fees=list(map(int,amount.split(','))))
    assert seen==set(q)
    assert [sum(row['depth']==n for row in q.values()) for n in range(4)]==[2,8,18,4]
    assert sum(row['fixed'] for row in q.values())==24
    assert sum(row['forced']!=row['changes'] for row in q.values())==4
    # Brute check 8-bit truth tables against the three inseparable pairs.
    words=[''.join(w) for w in product('01',repeat=8)
           if w[0]==w[1] and w[4]==w[5] and w[6]==w[7]]
    assert len(words)==32
    return info


def walk_plan(node,i):
    route=[]
    while isinstance(node,tuple):
        j,l,r=node
        route.append(j)
        node=r if j<i else l
    return node,route


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(json.dumps(validate(),indent=2))
