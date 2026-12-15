"""Whole runs and blocks of FOUR. Independent comparison on d=0..523.
No imports from the main enumeration. See finite.md.
"""
from fractions import Fraction as F
from itertools import accumulate,product
from math import comb
from hashlib import sha256

N=523
K=10**8
L=F("4.0396017")
H=F("4.0396018")
Q=113*K//1000
shape_scale=[(K*L.denominator**j,L.numerator**j) for j in range(N+1)]


def four():
    v=[10**6]
    def major(i):
        return sum(comb(8,4+j-i)*v[min(j,len(v)-1)] for j in range(max(0,i-4),i+5))
    for _ in range(8):
        v=[v[0]]+[(major(i)+263)//264 for i in range(1,len(v)+4)]
    assert min(v)>0 and 264 < L**4
    assert 2*major(0)-v[0]<=264*v[0]
    for i in range(1,len(v)+5):
        assert major(i)<=264*v[min(i,len(v)-1)]
    print("pure fourth powers, squared norm <=264")


def rows():
    # Each node starts a whole maximal run. A D run is entered from a
    # projected state. The next ascent may use the full final vector.
    live=[("",0,True,[1]),("D",-1,True,[1])]
    high=[{} for _ in range(N+1)]
    high[0][""]=K
    high[1]["D"]=K
    visited=0
    while live:
        key,balance,rise,row=live.pop()
        cap=N-len(key)
        if rise:
            cap=min(cap,1-balance)
        low=set()
        for n in range(1,cap+1):
            if rise:
                row=[row[0]]+[x+y for x,y in zip(row,row[1:])]+[row[-1]]
                s=key+"U"*n
            else:
                row=[row[0]+2*row[1]]+[x+y for x,y in zip(row[1:],row[2:])]+[row[-1]]
                s=key+"D"*n
            if n%4 in low:
                continue
            visited+=1
            num,den=shape_scale[len(s)]
            a=2*sum(x*x for x in row[1:])
            total=a+row[0]**2
            # A previous run of the same length modulo four can be
            # followed by plain fourth powers at no normalized gain.
            if total*num<=Q*den:
                low.add(n%4)
                if len(low)==4:
                    break
                continue
            if rise:
                # A legal cut after an ascent either includes the peak
                # projection or lies between complete plain blocks.
                if n%4==0 and balance+n<1:
                    high[len(s)][s]=(total*num+den-1)//den
                if a*num>Q*den:
                    if s not in high[len(s)]:
                        high[len(s)][s]=(a*num+den-1)//den
                    live.append((s,balance+n,False,[0]+row[1:]))
            else:
                high[len(s)][s]=(total*num+den-1)//den
                live.append((s,balance-n,True,row))
    print("whole run lengths tested",visited,"records",sum(map(len,high)))
    return high


def score(s):
    # Independent integer count by forward sums on lower row positions.
    i=j=prev=0
    active=[1]
    for c in s:
        if c=="U":
            i+=1
            if i>j+1:return 0
        else:
            j+=1
            active=list(accumulate(active+[0]*(i-prev)))
            if i>prev:
                active[i]=0
                for u in range(prev,i):
                    active[u]*=2
            prev=i
    return sum(active) if i==j else 0


def mirror(s):
    return "".join("D" if x=="U" else "U" for x in reversed(s))


def guess(d):
    if d<=6:
        return "UD"*d
    p,q=(2,2) if d%2 else ((2,3) if d<=12 else (1,2))
    return "UD"*p+"D"+"UUDD"*((d-1-p-q)//2)+"U"+"UD"*q


def run():
    four()
    hi=rows()
    # Compare an explicit feasible lower bound with all compatible
    # pairs of terminal cuts. A middle of length at most six remains.
    results=[]
    total=0
    assert F(Q,K)>1/L**2
    for d in range(N+1):
        cache={}
        def evaluate(s):
            if s not in cache:
                cache[s]=score(s)
            return cache[s]
        trial=guess(d)
        target=score(trial)
        if d<7:
            for w in product("UD",repeat=2*d):
                evaluate("".join(w))
        else:
            need=(target*K)**2 * H.denominator**(2*d)//H.numerator**(2*d)
            options=sorted(((bound,s) for i in range(d-3,d+1)
                            for s,bound in hi[i].items()),reverse=True)
            assert options and need>options[0][0]*Q, (d,need,options[0][0])
            for a,x in options:
                if a*options[0][0]<need:break
                for b,y in options:
                    if a*b<need:break
                    missing=2*d-len(x)-len(y)
                    for gap in product("UD", repeat=missing):
                        mid="".join(gap)
                        if x.count("U")+mid.count("U")+y.count("D")==d:
                            evaluate(x+mid+mirror(y))
        assert trial in cache and max(cache.values())==target
        winners=tuple(sorted(s for s,v in cache.items() if v==target))
        results.append((target,winners))
        total+=len(cache)
    print("lengths",len(results),"tested words",total)
    print("winners digest",sha256(repr(results).encode()).hexdigest())


if __name__=="__main__":
    run()
