"""Exact checks of the endpoint systems and the sign switch. No plotting code."""
from fractions import Fraction as Q
from controls import T,solve,I


def rank(a):
    m=[[Q(x) for x in row] for row in a]
    i=0
    for j in range(len(m[0])):
        p=next((r for r in range(i,len(m)) if m[r][j]),None)
        if p is None:
            continue
        m[i],m[p]=m[p],m[i]
        k=m[i][j]
        m[i]=[x/k for x in m[i]]
        for row in m[i+1:]:
            f=row[j]
            for b,z in enumerate(m[i]):
                row[b]-=f*z
        i+=1
    return i


def matrix_check(t,verbose=False):
    # Coordinate order 0,1,3,t,1+2t. The three pressure derivative rows
    # have been multiplied by their physical factors 2,8,2(1+t)^2.
    times=[Q(0),Q(1),Q(3),t,1+2*t]
    assert len(set(times))==5
    cols=[2*v for v in times[1:]]
    edges=[(0,1),(1,2),(3,4),(0,3),(2,4)]
    def arc(i,j):
        return [1/(2*(a+2*times[i]))-1/(2*(a+2*times[j])) for a in cols]
    m=[arc(i,j) for i,j in edges]
    assert all(x+y-z-u+v==0 for x,y,z,u,v in zip(*m))
    assert rank(m)==4
    for i in range(5):
        rows=m[:i]+m[i+1:]
        assert rank(rows)==4
        for j in range(4):
            b=[Q(int(j==l)) for l in range(4)]
            c=solve([row+[y] for row,y in zip(rows,b)])
            assert [sum(u*v for u,v in zip(row,c)) for row in rows]==b
        if verbose:
            print("dropped",edges[i],"remaining exact directions",rank(rows))
    # Match both connecting turns exactly and impose the earlier two
    # pressure upper bounds. The ordinary graph has no pressure return.
    level=[0,1,2,0,2]
    assert all(level[i]<level[j] for i,j in edges[:3])
    assert all(level[i]==level[j] for i,j in edges[3:])


def orbit(k):
    t=[2**j-1 for j in range(k+1)]
    S=sum((1+s)**2 for s in t[:-1])
    assert 3*S==4**k-1
    assert (t[-2]+1)**2<S<(t[-1]+1)**2
    print("links",k,"coefficient sum",S,"switch",(I(S).sqrt()-1).show(9))
    return S


if __name__=="__main__":
    matrix_check(T,True)
    for j in range(1,100):
        matrix_check(1+Q(j,50))
    print("99 distinct rational times, all five omissions checked separately")
    for k in range(2,9):
        orbit(k)
    threshold=I(5).sqrt()-1
    golden=(3-I(5).sqrt())/2
    assert (threshold/2+golden).a<=I(1).a<=(threshold/2+golden).b
    print("complement of the threshold half-time",golden.show(12))
