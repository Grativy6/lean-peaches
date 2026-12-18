"""Exact supporting planes for the 12-seat experiment. Python 3.11+, no packages.

A pair (a,b) stands for a + b*phi. No tolerance is used for incidence,
distances, order or orientation. Floating point belongs only to the display.
"""
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import re

HERE = Path(__file__).resolve().parent
Z = (0, 0)
P = (0, 1)
U = (1, 0)


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1])


def mul(a, b):
    x, y = a
    u, v = b
    return (x*u+y*v, x*v+y*u+y*v)


def sign(z):
    # Twice the value is u + v sqrt(5). Squaring is safe for opposite signs.
    u, v = 2*z[0]+z[1], z[1]
    if v == 0:
        return (u > 0)-(u < 0)
    if v < 0:
        return -sign((-z[0],-z[1]))
    return 1 if u >= 0 or 5*v*v > u*u else -1


def difference(p, q):
    return tuple(map(sub, p, q))


def dot(a, b):
    ans = Z
    for x, y in zip(a,b):
        ans = add(ans,mul(x,y))
    return ans


def cross(a,b):
    return tuple(sub(mul(a[i],b[j]),mul(b[i],a[j])) for i,j in ((1,2),(2,0),(0,1)))


def d2(a,b):
    x = difference(a,b)
    return dot(x,x)


def total(group):
    ans = (Z,Z,Z)
    for i in group:
        ans = tuple(map(add,ans,SEATS[i]))
    return ans


def rotate(v,j):
    return v[-j:]+v[:-j]


SEATS = [rotate((Z,(a,0),(0,b)),j) for j in range(3) for a,b in product((1,-1),repeat=2)]


def supports():
    # All singletons. For each zero coordinate take both pairs aligned on
    # their long coordinate. Enumerate all triples with three short edges.
    ico = [(i,) for i in range(12)]
    octa = [(i,i+2) for i in (0,1,4,5,8,9)]
    dode = [s for s in combinations(range(12),3)
            if all(d2(SEATS[i],SEATS[j]) == (4,0) for i,j in combinations(s,2))]
    cube = [s for s in dode if len({i//4 for i in s}) == 3]
    tetra = [s for s in cube if sign(dot3(total(s))) == 1]
    return dict(tetrahedron=tetra,cube=cube,octahedron=octa,icosahedron=ico,dodecahedron=dode)


def dot3(v):
    return mul(mul(v[0],v[1]),v[2])


def planes(points):
    result=set()
    for i,j,k in combinations(range(len(points)),3):
        a = points[i]
        normal = cross(difference(points[j],a),difference(points[k],a))
        if normal == (Z,Z,Z):
            raise ValueError("Collinear triple")
        signs = [sign(dot(normal,difference(b,a))) for b in points]
        if not any(signs):
            raise ValueError("Flat hull")
        if 1 not in signs or -1 not in signs:
            result.add(tuple(l for l,x in enumerate(signs) if x==0))
    return sorted(result)


# Vertices, edges, faces, sides of a face, faces at a vertex, edge length squared.
SPEC = {
    "tetrahedron": (4,6,4,3,3,(16,24)),
    "cube": (8,12,6,4,3,(8,12)),
    "octahedron": (6,12,8,3,4,(8,8)),
    "icosahedron": (12,30,20,3,5,(4,0)),
    "dodecahedron": (20,30,12,5,3,(4,4)),
}


def check(key,groups):
    v,e,f,p,q,edge = SPEC[key]
    points = list(map(total,groups))
    assert len(points)==len(set(points))==v
    assert len({dot(x,x) for x in points})==1
    faces = planes(points)
    assert len(faces)==f and all(len(face)==p for face in faces)
    distances = {(i,j):d2(points[i],points[j]) for i,j in combinations(range(v),2)}
    assert all(sign(sub(x,edge))>=0 for x in distances.values())
    edges = {pair for pair,x in distances.items() if x==edge}
    assert len(edges)==e and v-e+f==2
    for i in range(v):
        assert sum(i in face for face in faces)==sum(i in pair for pair in edges)==q
    for i,j in edges:
        assert sum(i in face and j in face for face in faces)==2
    cycles=[]
    for face in faces:
        # Every supporting polygon lies on the common sphere. Equal chords
        # and a single boundary cycle test regularity. Check diagonals too.
        cycle=[face[0]]
        while len(cycle)<p:
            cycle.append(min(j for j in face if j not in cycle
                             and tuple(sorted((cycle[-1],j))) in edges))
        assert tuple(sorted((cycle[0],cycle[-1]))) in edges
        for i,j in combinations(face,2):
            gap=abs(cycle.index(i)-cycle.index(j))
            side=gap in {1,p-1}
            want=edge if side else mul(edge, (2,0) if p==4 else (1,1))
            assert distances[i,j]==want
        cycles.append(cycle)
    if key in ("icosahedron","dodecahedron"):
        assert mul(edge,(1,1)) in distances.values()
    print(key, (v,e,f), "sides",p,"at each vertex",q,"squared edge",edge)
    return {"groups":groups,"points":points,"faces":cycles,"edges":sorted(edges)}


def main(save):
    all_data={name:check(name,g) for name,g in supports().items()}
    # Read the actual groups from the public Lean source, independently
    # reconstruct them above and reject mismatched order or membership.
    src=(HERE/"Solids.lean").read_text(encoding="utf-8")
    for name,groups in supports().items():
        match=re.search(r"^def "+name+r" : List Pattern := (.*)$",src,re.M)
        assert match and json.loads(match.group(1))==[list(g) for g in groups],name
    cube=set(supports()['cube'])
    assert set(supports()['tetrahedron']) < cube < set(supports()['dodecahedron'])
    assert {tuple(sorted(s)) for s in all_data['icosahedron']['faces']}==set(supports()['dodecahedron'])
    # Three raw binary examples use a fixed extra No to keep the cube on Hold.
    for name,room,sets in [
        ("tetrahedron",4,((i,) for i in range(4))),
        ("cube",4,((3,)+t for k in range(4) for t in combinations(range(3),k))),
        ("octahedron",4,combinations(range(4),2))]:
        profiles=[tuple(int(i in group) for i in range(room)) for group in sets]
        squared=[sum(x!=y for x,y in zip(a,b)) for a,b in combinations(profiles,2)]
        assert len(set(profiles))==SPEC[name][0] and squared.count(min(squared))==SPEC[name][1]
    js="const orchardSolids = "+json.dumps(all_data,separators=(",",":"))+";\n"
    dest=HERE/"vertices.js"
    if save:
        with dest.open("x",encoding="utf-8",newline="\n") as out:
            out.write(js)
    assert dest.read_bytes()==js.encode()
    print(f"All {sum(len(t['points']) for t in all_data.values())} displayed vertices, all supporting faces and all 12-seat histories agree.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cli=argparse.ArgumentParser()
    cli.add_argument("--save",action="store_true",help="Write a missing vertices.js")
    main(cli.parse_args().save)
