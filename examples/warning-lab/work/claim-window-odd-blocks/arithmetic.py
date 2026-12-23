"""Local independent tests using integer lcm, explicit common denominators and Pascal sums."""
from math import comb, lcm

def need(q, detail):
    if not q:
        raise ArithmeticError(detail)

def twos(n):
    need(n>0,n)
    return (n&-n).bit_length()-1

def prices(k):
    M=(k+1)//2
    L=lcm(*range(1,k+1))
    C=lcm(*range(1,k+1,2))
    U=sum(C//j for j in range(1,k+1,2))
    old=C<<(k.bit_length()-1+twos(U))
    new=L*(4 if k&(k+1)==0 else 1)
    return old,new,U

def depth(n,k):
    x=s=1
    for j in range(1,k+1):
        x=x*(n+1-j)//j
        s+=x
    return twos(s)

def verify():
    runs=0
    for k in range(3,514,2):
        h=(k+1)//2
        t=twos(h)
        d=max(k.bit_length()-1,t+2)
        old,new,U=prices(k)
        need(twos(U)==2*t,(k,"harmonic"))
        need(new==(lcm(*range(1,k+1,2))<<d),k)
        need(old==(new<<(2*(t-int(k&(k+1)==0)))),k)
        need(new*8<=3*4**k,(k,"size"))
        need(new%(2*k+2)==0,(k,"halfway"))
        if k in (3,7,11,15,23,31,63,127,255,511):
            print("k",k,"old depth",k.bit_length()-1+2*t,"new",d,"ratio",old//new)
        for u in range(d+1,d+8):
            for w in (1,3,5,7,13,31,59):
                n=(w<<u)-1
                need(depth(n,k)==u+2*t,(k,n,u))
                runs+=1
    print("PASS 256 odd limits through 513 and",runs,"exact depths")
    S=[1]*128
    pairs=0
    high=0
    later=[]
    for n in range(1,2049):
        for i in range(127,0,-1):S[i]+=S[i-1]
        for k in range(3,128,2):
            if k>=n:continue
            pairs+=1
            u=twos(n+1)
            t=twos((k+1)//2)
            if k<1<<u and t+3<=u:
                need(twos(S[k])==u+2*t,(n,k))
                high+=1
            if S[k].bit_count()==1:
                need(prices(k)[1]%(n+1)==0 and 8*(n+1)<=3*4**k,(n,k))
                if n!=2*k+1:later.append((n,k))
    need(later==[(23,3)],later)
    print("PASS",pairs,"non-saturated cells,",high,"under the exact depth hypotheses, later hits",later)
    for n,k,d in [(15,7,14),(23,9,4),(31,7,9),(23,3,11)]:
        need(depth(n,k)==twos(sum(comb(n+1,j) for j in range(1,k+1,2)))==d,(n,k))
    need(8*24==3*4**3,"sharp")
    print("PASS both dropped hypotheses and equality at (23,3)")

if __name__=="__main__":
    verify()
