"""Read eight squared measurements under one shared fault. Python 3.11+.

The original Gen 1 demonstration and tests are in original/. This is a new
implementation. It tries each possible position by exact elimination.
"""
import argparse
from fractions import Fraction
from itertools import combinations
import json

RIVAL=(22,64,17,54,7,47,71,797)
SAME=(24,64,17,54,7,47,71,783)
TIE=(24,62,17,52,7,45,69,765)
NAMES=('AB','AC','AD','BC','BD','CD','P','Q')


def products(w):
    return tuple(x*y for x,y in combinations(w,2))


CHECK=products((1,1,-1,-1))
DESIGNS=tuple((name,w,products(w)) for name,w in [
    ('Porch',(1,2,-4,1)),('Dust',(1,7,-3,-5))])


def exact(x):
    if type(x) not in (str,int,Fraction):
        raise ValueError('Enter an integer or a rational string')
    try:
        return Fraction(x)
    except (ZeroDivisionError,ValueError) as exc:
        raise ValueError('Invalid rational') from exc


def euclidean(edges):
    ab,ac,ad,bc,bd,cd=map(exact,edges)
    if min(ab,ac,ad,bc,bd,cd)<0:return False
    # Twice the Gram matrix with D at zero.
    a,b,c=2*ad,2*bd,2*cd
    u,v,w=ad+bd-ab,ad+cd-ac,bd+cd-bc
    two=(a*b-u*u,a*c-v*v,b*c-w*w)
    three=a*b*c+2*u*v*w-a*w*w-b*v*v-c*u*u
    return min(*two,three)>=0


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def repairs(raw,team):
    rows=(CHECK+(1,0),team[2]+(0,1))
    delta=[-dot(row,raw) for row in rows]
    if not any(delta):
        yield None,raw
        return
    for j in range(8):
        nonzero=[i for i in range(2) if rows[i][j]]
        shift=delta[nonzero[0]]/rows[nonzero[0]][j]
        if shift and all(row[j]*shift==d for row,d in zip(rows,delta,strict=True)):
            yield j,raw[:j]+(raw[j]+shift,)+raw[j+1:]


def inspect_packet(squares=RIVAL,label='',cutoff=23):
    if type(label)!=str or len(label)>3 or set(label)-set('01'):
        raise ValueError('Use zero to three binary label positions')
    if not isinstance(squares,(list,tuple)) or len(squares)!=8:
        raise ValueError('Expected eight squared measurements')
    raw=tuple(map(exact,squares))
    k=exact(cutoff)
    cases=[]
    for bit,team in enumerate(DESIGNS):
        flips=sum(c!=str(bit) for c in label)
        if flips>1:continue
        for idx,clean in repairs(raw,team):
            price=flips+int(idx is not None)
            if price>1 or min(clean)<0 or not euclidean(clean[:6]):continue
            cases.append(dict(question=team[0],geometry=list(map(str,clean[:6])),
                    original_squares=list(map(str,clean)),
                    changed_reading=NAMES[idx] if idx is not None else None,
                    label_flips=flips,cost=price,passes=clean[0]<=k))

    def common(key):
        if cases and all(r[key]==cases[0][key] for r in cases):
            return cases[0][key]
        return None
    verdict='outside_model' if not cases else {True:'yes',False:'no',None:'open'}[common('passes')]
    return dict(received=list(map(str,raw)),label=label,cutoff=str(k),explanations=cases,
                geometry=common('geometry'),original_squares=common('original_squares'),
                question=common('question'),conclusion=verdict)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('values',nargs='*')
    parser.add_argument('--label',default='')
    parser.add_argument('--cutoff',default='23')
    a=parser.parse_args()
    try:
        print(json.dumps(inspect_packet(a.values or RIVAL,a.label,a.cutoff),indent=2))
    except ValueError as error:
        parser.error(str(error))
