"""Seven fixed arrows. All positions use denominator 3; all tests are exact.
Coefficients are in the order 1, phi, sqrt(2), phi*sqrt(2).
"""
from itertools import product,combinations
from pathlib import Path
import argparse
import json

HERE=Path(__file__).resolve().parent
O=(0,0,0,0)
U=(1,0,0,0)
P=(0,1,0,0)


def sign(pair):
    # Test 2*(a+b*phi) = 2a+b + b*sqrt(5).
    a,b=pair
    if b==0:return (a>0)-(a<0)
    if b<0:return -sign((-a,-b))
    return 1 if 2*a+b>=0 or 5*b*b>(2*a+b)**2 else -1


def add(*xs):
    return tuple(sum(c) for c in zip(*xs,strict=True))


def scale(k,x):
    return tuple(k*a for a in x)


def diff(x,y):
    return add(x,scale(-1,y))


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e+b*f+2*(c*g+d*h), a*f+b*e+b*f+2*(c*h+d*g+d*h),
            a*g+b*h+c*e+d*f, a*h+b*g+b*h+c*f+d*e+d*f)


def vec(*v):
    return tuple(add(*col) for col in zip(*v,strict=True))


def times(k,v):
    return tuple(scale(k,x) for x in v)


def dot(x,y):
    return add(*(mul(a,b) for a,b in zip(x,y,strict=True)))


def length(x):
    return dot(x,x)


def rotate(x,n):
    return x[-n:]+x[:-n]


# Numerators of the seven arrows and center.
X=scale(3,U)
T=scale(3,P)
K=(1,-1,0,1)
L=(0,-1,1,-1)
C=(X,X,X)
SIX=[rotate((O,X,scale(s,T)),i) for i in range(3) for s in (1,-1)]
A=(O,K,add(T,scale(-1,X),L))
G=(O,diff(X,K),diff(X,L))
ARROWS=[A]+SIX[1:]+[G]


def point(mask,arrows):
    return vec(times(-1,C),*(a for j,a in enumerate(arrows) if mask>>j&1))


def text(mask):
    return ''.join(s for i,s in enumerate("ABCDEFG") if mask>>i&1)


def cyclic(y,z):
    return {rotate((O,scale(i,y),scale(j,z)),k)
            for k in range(3) for i,j in product((1,-1),repeat=2)}


def build():
    assert vec(A,G)==SIX[0] and vec(*ARROWS)==times(2,C)
    assert add(mul(K,K),mul(L,L))==scale(9,U)
    assert add(mul(diff(P,U),K),mul(P,L))==scale(-3,U)
    points={s:point(s,ARROWS) for s in range(128)}
    assert len(set(points.values()))==128
    assert all(points[127-s]==times(-1,v) for s,v in points.items())
    together={s:v for s,v in points.items() if s&1==s>>6}
    assert len(together)==64 and all(together[s]==point(s%64,SIX) for s in together)
    # Four exact concentric shells. Use the two outer shells for this study.
    shapes={}
    cube=set(product((T,scale(-1,T)),repeat=3))
    models={'icosahedron':cyclic(T,add(T,X)),
            'dodecahedron':cube | cyclic(add(T,X),X),
            'cube':cube,
            'tetrahedron':{p for p in cube if sum(q==T for q in p)%2==1}}
    for name,model in models.items():
        shapes[name]=sorted(m for m,p in together.items() if p in model)
        assert set(together[m] for m in shapes[name])==model
    # Three vertices and their antipodes.
    ids=(63,15,29)
    tri=[points[m] for m in ids]
    assert tri==[(X,K,L),(scale(-1,X),K,L),(O,add(K,diff(T,X)),add(L,T))]
    assert all(dot(a,b)==O for a,b in combinations(tri,2))
    assert all(length(v)==scale(18,U) for v in tri)
    shapes['octahedron']=[*ids,*(127-m for m in ids)]
    # Derive the edges from the known distances for each family in this frame.
    phi2=add(P,U)
    edgesq={'tetrahedron':scale(72,phi2),'cube':scale(36,phi2),
            'octahedron':scale(36,U),'icosahedron':scale(36,phi2),'dodecahedron':scale(36,U)}
    spec={'tetrahedron':(4,6,3),'cube':(8,12,3),'octahedron':(6,12,4),
          'icosahedron':(12,30,5),'dodecahedron':(20,30,3)}
    view={}
    for name,ids in shapes.items():
        n,e,deg=spec[name]
        assert len(set(ids))==len(ids)==n and 0 not in ids
        assert len({length(points[i]) for i in ids})==1
        chords={(i,j):length(vec(points[i],times(-1,points[j]))) for i,j in combinations(ids,2)}
        edges=[ij for ij,d in chords.items() if d==edgesq[name]]
        assert len(edges)==e and all(sum(i in t for t in edges)==deg for i in ids)
        assert all(c==d==0 and sign((a,b))>0 for a,b,c,d in chords.values())
        assert all(sign(diff(d,edgesq[name])[:2])>=0 for d in chords.values())
        print(name,n,'vertices',e,'edges',', '.join(map(text,ids)))
        view[name]=dict(masks=ids,edges=edges)
    assert len(set().union(*shapes.values()))==38
    return dict(arrows=ARROWS,center=C,denominator=3,solids=view)


def main(save):
    data=build()
    out=HERE/"seven.js"
    contents="const seven = "+json.dumps(data,separators=(',',':'))+";\n"
    if save:
        with out.open('x',encoding='utf-8',newline='\n') as f:f.write(contents)
    assert out.read_bytes()==contents.encode()
    print("All five share (1,1,1). All 38 groups nonempty. All 128 private sums distinct.")


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    cli=argparse.ArgumentParser()
    cli.add_argument('--save',action='store_true')
    main(cli.parse_args().save)
