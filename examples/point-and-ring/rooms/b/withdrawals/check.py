"""Directed links, withdrawals, Dyck paths and three physical controls.
Pure Python, with no changes to any saved evidence.
"""
from fractions import Fraction as Q
from math import comb
from itertools import product
from collections import Counter
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,require


def loop(press,turns):
    """Each turn pair a,b denotes the signed lower bound from a to b."""
    forward=[(t,2*t+1) for t in press]
    edges=forward+[(b,a) for a,b in turns]
    graph={x:set() for edge in edges for x in edge}
    for a,b in edges:
        graph[a].add(b)
    for a,b in forward:
        seen={b}
        todo=[b]
        while todo:
            for x in graph[todo.pop()]:
                if x not in seen:
                    seen.add(x)
                    todo.append(x)
        if a in seen:
            return True
    return False


def all_intervals(n):
    return [(i,j,(1<<j)-(1<<i)) for i in range(n) for j in range(i+1,n+1)]


def minimal(f):
    return tuple(sorted(i for i in f if not any(i!=j and i&j==j for j in f)))


def dyck(n,small):
    path=""
    left=right=0
    for i,j,m in all_intervals(n):
        if m in small:
            assert i+1>left and j>right and j>=i+1
            path+="U"*(j-right)+"D"*(i+1-left)
            right,left=j,i+1
    path+="U"*(n+1-right)+"D"*(n+1-left)
    return path


def decode(path):
    up=down=0
    result=[]
    for i,symbol in enumerate(path):
        if symbol=="U":
            up+=1
        else:
            down+=1
        assert up>=down
        if path[i:i+2]=="DU":
            result.append((1<<up)-(1<<(down-1)))
    assert up==down
    return tuple(sorted(result))


def boards(n):
    times=[2**j-1 for j in range(n+1)]
    intervals=all_intervals(n)
    queries=sorted(range(1<<n),key=lambda x:(x.bit_count(),x))
    questions=["drop"+str(i) for i in range(n+1)]+["both"]
    subjects={q:"Pattern of results under at most "+str(i)+" pressure withdrawals"
              for i,q in enumerate(questions[:-1])}
    subjects["both"]="Pattern when a named turn may also be the only eligible turn"
    rows=[]
    verify={}
    for mask in range(1,1<<len(intervals)):
        sel=[k for k in range(len(intervals)) if mask&(1<<k)]
        turns=[(times[i],times[j]) for k in sel for i,j,m in [intervals[k]]]
        f=[intervals[k][2] for k in sel]
        small=minimal(f)
        path=dyck(n,small)
        assert decode(path)==small
        code=""
        answers={}
        for d in queries:
            P=[times[i] for i in range(n) if not d&(1<<i)]
            result=loop(P,turns)
            assert result==any(d&a==0 for a in small)
            code+="1" if result else "0"
            answers["drop"+str(d.bit_count())]=code
        assert code[0]=="1" and code[-1]=="0"
        assert verify.setdefault(code,(path,small))==(path,small)
        answers["both"]="".join("1" if i in sel else "0" for i in range(len(intervals)))
        rows.append(dict(id="family"+str(mask),reading="already inside",answers=answers))
    assert len(verify)==len(set(verify.values()))==comb(2*n+2,n+1)//(n+2)-1
    return {"questions":questions,"subjects":subjects,"states":rows}


def check_prices():
    expected=[[1,1,1],[1,4,4,7],[1,7,13,13,63],[1,11,32,41,41,1023]]
    for n,expected_counts in enumerate(expected,1):
        board=boards(n)
        counts=[len({r["answers"][q] for r in board["states"]}) for q in board["questions"]]
        print("links",n,"nonempty logs",len(board["states"]),"profile counts",counts)
        assert counts==expected_counts
    for n in range(1,11):
        by_size=[comb(n,j)**2-(comb(n,j+1)*comb(n,j-1) if j else 0) for j in range(n+1)]
        assert sum(by_size)==comb(2*n+2,n+1)//(n+2)
    counts=Counter()
    for row in boards(4)["states"]:
        counts[row["answers"]["drop4"]]+=1
    print("four-link fibers",len(counts),"largest",max(counts.values()))


def controls():
    a=Q(1,1024)
    small=13*a*(a+6)/216
    assert small==Q(79885,226492416) and small<Q(1,2500)
    for name,A,c,truth in [("pull 0",1,small,(False,True,True)),
                            ("pull 1",27,0,(True,False,True)),
                            ("pull turn",1,0,(True,True,False))]:
        f=[(Q(18),A),(a,c)]
        def D(t):
            return sum(g*h/(2*(x+2*t)*(y+2*t)*(x+y+4*t)) for x,g in f for y,h in f)
        J=sum(g*3/(x*(x+6)) for x,g in f)
        tests=(D(0)<=Q(1,32),D(1)<=Q(1,256),J>=Q(3,16))
        assert tests==truth
        ref=I(12).sqrt()*A*exp(I("-.5"))/576
        disk=3*A*exp(I("-.375"))/576+I(c)/12
        require(ref>disk,"remote advantage")
        print(name,"D0",str(D(0)),"D1",str(D(1)),"turn",str(J))
        print("speed gap lower at squared radius 12",(ref-disk).show(11))
    print("clock controls")
    for a,c in product([Q(1,3),Q(999,1000),Q(1),Q(1001,1000),Q(2,3),Q(2)],
                       [Q(0),Q(1)]):
        result=loop([c,a+c],[(c,3*a+c)])
        assert result==(3*a==1+c or a==1+c)
        print("a",a,"c",c,"reference at actual times forced",result)


if __name__=="__main__":
    controls()
    check_prices()
