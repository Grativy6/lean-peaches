"""Bind the exact schedules, independently check adaptive lengths and pricing."""
import json
from visits import HERE,walk,reply,cutoff,capacity,run
from check import verify,clear


def export():
    table={}
    lookup=[80]*128
    first={}
    for d in range(80):
        bits=""
        def ask(menu):
            nonlocal bits
            assert table.setdefault(bits,menu)==menu
            answer=[reply(158,150,d,v) for v in menu]
            bits+="".join("Y" if k else "N" for k in answer)
            return answer
        assert walk(158,150,(1,1,3,3),ask)==[d]
        pos=int(bits.replace("Y","1").replace("N","0"),2)
        assert lookup[pos]==80
        lookup[pos]=d
        first.setdefault(bits[:2],[]).append(d)
    page=(HERE/"try.html").read_text()
    menus=json.loads(page.split("const book=")[1].split(";")[0])
    assert menus==json.loads(json.dumps(table))
    source=(HERE/"Eighty.lean").read_text()
    stored=json.loads(source.split("def labels : List ℕ :=")[1].split("def lookup")[0].strip())
    assert stored==lookup
    print("80 unique transcripts and",len(menus),"menus agree with the worksheet")
    for k,xs in sorted(first.items()):
        print(k,len(xs),"possibilities in",1+sum(j>i+1 for i,j in zip(xs,xs[1:])),"runs")
    for s in [(1,1,2,3),(1,1,3,2),(1,1,3,3)]:
        print("80-case limits",s,"capacity with seven replies",capacity(4,1,s,7)[0])
    assert [capacity(4,1,s,7)[0] for s in ((1,1,2,3),(1,1,3,2),(1,1,3,3))]==[78,79,80]
    for s in [(1,2),(2,1),(3,1),(1,3)]:
        print("seven-case limits",s,"capacity with allowed replies",capacity(4,1,s,sum(s))[0])
    for s in [(4,4),(2,5)]:
        print("35-case limits",s,"capacity with seven replies",capacity(5,1,s,7)[0])


def sample():
    # Deliberately include longer budgets and zero-capacity visits.
    trials=[(2,0,2,2),(1,1,3,3),(1,1,1,3,3),(1,1,1,1,2,3),
            (1,1,1,1,1,1,2),(0,1,0,2,2,1,1),(1,0,1,2,0,1,2),
            (2,3,1,2,1),(3,1,2,1,2,2),(4,2,1,1,1),(3,3,1,1),(1,1,3,4)]
    outcomes=[0,0]
    for slots in trials:
        for b in [12,24,48,68,137,158,192,211,257,319,397,400]:
            for t in sorted(set([0,1,2,3,4,5,b//3,b//2,2*b//3,b-1,b-3,b-6,b-8,b-10,b-16])):
                if 0<=t<b:
                    x=verify(b,t,slots)
                    outcomes[x is not None]+=1
        clear()
    print("additional schedules",outcomes,"[infeasible, feasible]")


if __name__=="__main__":
    export()
    sample()
    for case in [(12,9100,4,(2,1)),(68,758,15,(4,4)),(68,758,15,(2,5))]:
        b,n,d,slots=case
        run(b,cutoff(n),d,slots)
