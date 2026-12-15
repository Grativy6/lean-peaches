"""Independent four-link count using cuts, without the panel enumeration.
Digits 1..m are sole suppliers, 0 means missing and m+1 means always backed.
"""
from itertools import product
from collections import Counter
from visits import Line, as_logs, by_runs

line=Line(4)
a,p,x,z,b,q,y,c,r,d=[line.bit[e] for e in line.edges]
u1,u2,u3,u4=a,p|b,x|q|c,y|r|d
short=(a,p,b,q,c,r,d)
cuts=list(line.cuts(0,4))
openable=tuple(min((cut&g).bit_count()for cut in cuts)<=1 for g in range(1024))


def options(m):
    return range(m+2)


def words(n,m,used=0):
    # Up to renaming. No missing short digit is needed in a hard case.
    if not n:
        yield ()
        return
    for j in [m+1,*range(1,min(m,used+1)+1)]:
        for rest in words(n-1,m,max(used,j if j<=m else 0)):
            yield (j,)+rest


def groups(m,failed):
    seen={}
    for w in options(m):
        signature=tuple(w!=0 and w!=s for s in failed)
        seen.setdefault(signature,[]).append(w)
    return [v for v in seen.values() if len(v)>1]


def views(m,code):
    f,g,h,i,j,k,l=code
    if f==g==m+1 or h==i==m+1:return
    P={f,g,i,j}-{m+1}
    Q={h,i,k,l}-{m+1}
    for X,Y in product(groups(m,P),groups(m,Q)):
        if len(X)*len(Y)*(m+2)>m**3:
            yield X,Y


def supports(m,code,jx,jy):
    data=list(zip(short,code))+[(x,jx),(y,jy)]
    return tuple(sum(flag for flag,w in data if w and w!=h) for h in range(1,m+1))


def exposed(G):
    # With one change, try every prefix ending at visit 1, 2 or 3.
    # The unrestricted calculation concatenates all choices per visit.
    prefix=[{s&k for s in G}for k in (u1,u2,u3)]
    free={A|B|C for A,B,C in product(*prefix)}
    old=set()
    one=set()
    full=set()
    for w,g in enumerate(G,1):
        if openable[g]:old.add(w)
        if any(openable[(h&t)|(g&~t)] for h in G for t in (u1,u1|u2,u1|u2|u3)):
            one.add(w)
        if any(openable[h|(g&u4)] for h in free):full.add(w)
    return old,one,full


def price(m,S):
    return len({tuple(w!=0 and w!=s for s in S)for w in options(m)})


def hard_cases(m):
    tally=Counter()
    maximum=[0,0]
    for code in words(7,m):
        for X,Y in views(m,code):
            tally["greatest"]+=1
            S0=None
            sizes=[0,0]
            for jy in Y:
                always=None
                for jx in sorted(X,reverse=True):
                    old,one,full=exposed(supports(m,code,jx,jy))
                    assert old<=one<=full
                    if S0 is None:S0=old
                    assert old==S0
                    if old:continue
                    assert jx!=0 and max(X)==m+1
                    if jx==m+1:
                        always=one
                        assert len(always)<=2
                        if len(X)==len(Y)==m:
                            assert len(full)<=1
                            assert not full.intersection(code[0:2])
                    else:assert one<=always|{jx}
                    for i,S in enumerate((one,full)):
                        sizes[i]+=price(m,S)
            if not S0:
                tally["hidden"]+=1
                for i,t in enumerate(sizes):
                    maximum[i]=max(maximum[i],t)
                assert sizes[0]<=m**3 and sizes[1]<=m*m*(m+1),(m,code,X,Y,sizes)
    print(m,"names, hard groups",tally["greatest"],"globally hidden",tally["hidden"],
          "maxima in hidden groups",maximum)


def families(m,limit):
    M=m+1
    code=(1,1,M,1,1,1,1) if limit==1 else (M,1,2,M,1,M,2)
    for jx,jy,jz in product(range(2,M+1),[w for w in range(1,M+1) if w!=(1 if limit==1 else 2)],
                              range(2,M+1) if limit==1 else options(m)):
        if limit==2 and jx==M and jz not in (0,M):continue
        data={**dict(zip(short,code)),x:jx,y:jy,z:jz}
        tags={e:0 if data[v]==M else data[v] for e,v in line.bit.items() if data[v]}
        yield as_logs(line,m,tags)


def check_family(m,limit):
    # Directly compute all of the labels with the general visit routine.
    old=set()
    new=set()
    for src in families(m,limit):
        old.add(by_runs(line,src,1,0))
        label=by_runs(line,src,1,limit)
        assert label not in new
        new.add(label)
    assert len(old)==1 and len(new)==m*m*(m+limit-1)
    print(m,"names",limit,"changes",len(new),"distinct upgrades under one old report")


if __name__=="__main__":
    for m in range(2,9):
        hard_cases(m)
        if m<=5:
            check_family(m,1)
            check_family(m,2)
