"""Classify actual solid vertex sets at the single center and scale surviving removals.py."""
import json, math, sys
from pathlib import Path
from collections import Counter
from removals import cliques,prod
import verify as v

def inventory():
    words,m=v.words()
    s={}
    defaults=v.targets()
    for name,items in defaults.items():
        n,*_,r=v.spec[name]
        cand=sorted(p for p in words if v.dot(p,p)==r)
        assert v.dot(m,m)!=r
        if name=="tetrahedron":
            sets=[set(pts)for pts in cliques(cand,4,lambda a,b:v.dot(a,b)==v.sc(-8))]
        else:
            half=[t for t in cand if t<v.flip(t) and v.flip(t)in words]
            def ok(a,b):
                w=v.dot(a,b)
                if name=="octahedron":return w==v.O
                x=v.mul(w,w);y=v.mul(r,r)
                if name=="dodecahedron":return prod(x,9) in [y,prod(y,5)]
                return prod(x,5 if name=="icosahedron" else 9)==y
            sets=[set(pts)|{v.flip(t)for t in pts}for pts in cliques(half,n//2,ok)]
        assert items in sets
        sets.remove(items)
        sets.insert(0,items)
        assert len(set(map(frozenset,sets)))==len(sets)
        s[name]=[]
        # Every admissible set must itself pass the full face and distance checks.
        for q in sets:
            t=v.check({name:q},(words,m),lambda *args:None)['shapes'][name]
            s[name].append(t)
        print(name,len(sets),'positions. Histories per corner in drawing one',dict(sorted(Counter(map(len,s[name][0]['groups'])).items())))
    assert list(map(len,s.values()))==[2,6,1,2,1]
    xs=[t for t in s['dodecahedron'][0]['groups']if len(t)==1]
    uses=[sum(t[0]>>i&1 for t in xs)for i in range(13)]
    assert len(xs)==14 and uses==[7]*13
    print(len(xs),'single-history D vertices, uses of each chair',uses)
    sites={vtx for name in s for shape in s[name] for vtx in shape['points']}
    print('All choices at the certified center and scale',math.prod(map(len,s.values())))
    print('Distinct sites',len(sites),'and groups',sum(len(words[j])for j in sites))
    # The smaller dodecahedron is the larger one, divided by phi and reflected.
    def shrink(p):
        return tuple(tuple(c//2 for c in v.mul(x,v.sc(-1,1))) for x in (p[0],p[2],p[1]))
    inner={shrink(p) for p in defaults['dodecahedron']}
    assert len(inner)==20 and all(t in words and v.dot(t,t)==v.sc(48) for t in inner)
    assert all(tuple(v.mul(x,v.sc(1,1)) for x in shrink(p))==tuple(prod(x,2) for x in (p[0],p[2],p[1]))for p in defaults['dodecahedron'])
    cubes=[set(shape['points'])for shape in s['cube']]
    meetings=[len(k&inner)for k in cubes]
    assert meetings==[8,8,2,8,8,8] and set.union(*(z for z in cubes if z<=inner))==inner
    assert cubes[2]&inner=={v.v(i,i,i) for i in (-4,4)}
    print('Cube corners on the smaller dodecahedron',meetings)
    return {k:lst[1:]for k,lst in s.items() if len(lst)>1}
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use assertions')
    text=json.dumps(inventory(),separators=(',',':'))+'\n'
    path=Path(__file__).with_name('alternatives.json')
    if '--save' in sys.argv:
        with path.open('x',newline='\n') as out:out.write(text)
    assert path.read_bytes()==text.encode()
