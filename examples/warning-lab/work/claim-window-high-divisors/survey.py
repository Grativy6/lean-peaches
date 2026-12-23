"""Find first exits with integer arithmetic. Each witness can be checked separately."""
import json,sys
from pathlib import Path
from math import lcm

def need(ok,what):
    if not ok:raise ArithmeticError(what)

def depth(v):
    if not v:raise ValueError("zero")
    return (v&-v).bit_length()-1

def direct(k,n):
    c=s=1
    for i in range(1,k+1):
        c,rem=divmod(c*(n+1-i),i)
        need(not rem,"nonintegral coefficient")
        s+=c
    return s

def masked(k,q,x,bits):
    """Evaluate S(qx-1) with only the requested number of low bits."""
    m=1<<bits
    c=s=1
    # In every factor (qx-j)/j, the full two-part of j divides q.
    for j in range(1,k+1):
        h=j&-j
        c=c*((q//h*x)*pow(j//h,-1,m)-1)&(m-1)
        s+=c
    return s&(m-1)

def block(k):
    if k<9 or not k%2 or k==11:raise ValueError("separate cases")
    u=k.bit_length()-1
    q=1<<u
    r=(k+1-q)//2
    e=2*u-3 if 4*r in (q,2*q) else 2*depth(r)
    return u,q,r,e,q-1-u-e

def flags(k,L,fast=True):
    u,q,r,e,h=block(k)
    x=1
    d=h
    limit=L//q
    last=2*k-u-e
    need(h>=1 and (r*4!=q or h>=2),"initial class")
    while x<=limit and d<last:
        # Linear interpolation in a sufficiently small 2-adic interval.
        # Only the explicit witness is trusted by the later Lean check.
        step=min(last-d,max(1,d-e)) if fast else 1
        b=u+e+d
        sx=masked(k,q,x,b+step)
        need(sx%(1<<b)==0,"bad current lift")
        if step==1:
            a=sx>>b
        else:
            z=masked(k,q,x+(1<<d),b+step)-sx
            need(depth(z)==b,("slope",k,d))
            a=(-(sx>>b)*pow(z>>b,-1,1<<step))% (1<<step)
        x+=a<<d
        d+=step
    if x<=limit:
        need(masked(k,q,x,2*k)==0,("candidate",k))
        return {"k":k,"x":str(x),"j":d-h,"exit":False}
    while x%(1<<(d-1))>limit:
        d-=1
        x%=1<<d
    before=x%(1<<(d-1))
    need(before<=limit<x<1<<d and d>h,("size",k))
    need(masked(k,q,x,u+e+d)==0,("witness",k))
    need(depth(masked(k,q,before,u+e+d))==u+e+d-1,("minimality",k))
    return {"k":k,"x":str(x),"j":d-h,"exit":True}

def search(end):
    L=1
    for k in range(1,end+1):
        L=lcm(L,k)
        if k<9 or k==11 or k%2==0:continue
        result=flags(k,L)
        if k<=63:
            need(result==flags(k,L,False),("one bit",k))
        yield result


def readback(certs):
    """Check in a second form using only integer products modulo k! times the requested power."""
    L=1
    out=[]
    fact=1
    for k in range(1,1024):
        L=lcm(L,k)
        fact*=k
        if k<9 or k==11 or k%2==0:continue
        c=next(certs)
        need(c['k']==k and c['exit'],("index",k))
        u,q,r,e,h=block(k)
        j=c['j']
        x=int(c['x'])
        prev=x%(1<<(h+j-1))
        need(1<=j<=2*k-q+1 and (x&1)==1 and (4*r!=q or x%4==1),("cell",k))
        need(x<1<<(h+j) and q*prev<=L<q*x,("sizes",k))
        p=q-1+j
        m=fact<<p
        for a,expected in [(x,0),(prev,m//2)]:
            term=total=1
            for i in range(1,k+1):
                term=term*(q*a-i)%m
                total=(total*i+term)%m
            need(total==expected,("scaled comparison",k,a))
            if k<=127:
                need(direct(k,q*a-1)*fact%m==expected,("exact comparison",k))
        out.append([j,format(x,"x")])
    need(next(certs,None) is None,"trailing rows")
    return out

def eleven():
    items=[]
    for x in range(1,6931,2):
        s=direct(11,8*x-1)
        if depth(s)>=22:items.append([x,depth(s),str(s)])
    need([z[0] for z in items]==[3,4067,4099],"eleven")
    return items

def variations():
    regular=miss=low=high=0
    for u in range(3,9):
        q=2**u
        for r in range(1,q//2+1):
            k=q+2*r-1
            values={x:direct(k,q*x-1) for x in range(1,12,2)}
            for x,A in values.items():
                for y,B in values.items():
                    if y>=x:continue
                    v=depth(y*A-x*B)-depth(x-y)-u
                    if r*4==q:
                        need(v>=2*u-3,("boundary",k,x,y))
                        need((v==2*u-3)==((x+y+(2 if u==3 else 0))%4==2),
                             ("phase",k,x,y))
                        miss+=1
                        low+=v==2*u-3
                    elif r*2==q:
                        need(v==2*u-3,("end",k,x,y))
                        high+=1
                    else:
                        need(v==2*depth(r),("interior",k,x,y))
                        regular+=1
    return [regular,miss,low,high]

if __name__=="__main__":
    target=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("cells.json")
    cells=readback(search(1023))
    v=variations()
    payload={"proofs":cells,"eleven":eleven(),"pairs":v}
    raw=(json.dumps(payload,separators=(',',':'))+"\n").encode()
    if not target.is_file():
        with target.open("xb") as f:f.write(raw)
    need(target.read_bytes()==raw,"changed witness table")
    print("PASS",len(cells),"first stops and predecessors via factorial residues")
    print("Direct counts through 127, one-digit search through 63")
    print("Matches, quarter exceptions, uniform one-bit delays among them, final halves",v)
    print("11 swaps",payload["eleven"])
