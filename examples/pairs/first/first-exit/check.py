"""Replay the checked tickets, then verify the numbers by other integer routes."""
from collections import Counter
from math import lcm
from pathlib import Path
import certificates


def check(ok,context):
    if not ok:
        raise ArithmeticError(context)


def count(n,k):
    y=s=1
    for j in range(1,k+1):
        y,r=divmod(y*(n+1-j),j)
        check(r==0,'row recurrence')
        s+=y
    return s


def zeros(n,k,depth):
    # Direct recurrence for k! times the sum. Carry exactly the power of
    # two in k! along with the requested bits. Works on enormous row numbers.
    w=k-k.bit_count()
    mask=(1<<(depth+w))-1
    y=s=1
    for i in range(k):
        y=(n-i)*y & mask
        s=(s*(i+1)+y)&mask
    return s==0


def seventeen():
    B=lcm(*range(1,18))//16
    check(B==765765,17)
    cap,div=[],[]
    for x in range(3,B+1,2):
        n=16*x-1
        s=count(n,17)
        v=(s&-s).bit_length()-1
        cap.append((v,x))
        if B%x==0:
            div.append((v,x))
    check(len(cap)==382882 and len(div)==95,'domains')
    check(max(cap)==(24,161793) and max(div)==(11,385),'last survivors')
    check(sum(v==24 for v,x in cap)==1 and sum(v==11 for v,x in div)==1,'ties')
    for label,rows in [('size only',cap),('divisor',div)]:
        best,x=max(rows)
        print(label,len(rows),'candidates, price',best+1,'last x',x,'row',16*x-1)
    print('required zeros | size only | divisor')
    for d in [0,1,5,6,7,8,9,10,11,12,15,16,18,20,23,24,25,34]:
        print(d,sum(v>=d for v,_ in cap),sum(v>=d for v,_ in div))
    check([x for x in range(2,876) if x%256 in (1,69)]==
        [69,257,325,513,581,769,837], 'seven options')
    for x in [69,257,325,513,581,769,837]:
        check(B%x,'small factor')
    check(385*1989==B and 161793+2**20==1210369 and B%161793,'controls')
    for x in (385,161793,1210369):
        s=count(16*x-1,17)
        print('x',x,'remainder',B%x,'zeros',(s&-s).bit_length()-1,'ones',s.bit_count())


def price(B,b,a,s):
    small=1<<s
    u=a%small
    factor=1+(u<<b)
    # Recover the least nonnegative cofactor residue directly.
    modulus=1<<(s+b)
    v=(B*pow(factor,-1,modulus))%modulus
    return u,v>>b,u*(v>>b),B>>(2*b)


def higher():
    tally=Counter()
    for file,_,rows in certificates.tables():
        q=int(file.stem[7:])
        B=lcm(*range(1,2*q))//q
        check(q*B==lcm(*range(1,2*q)) and B%2==1,q)
        for record in rows:
            kind,k,c=record[:3]
            tally[kind]+=1
            n=q*c-1
            if kind=='constant':
                check(not zeros(n,k,record[3]),record)
            elif kind=='halfway':
                check(n==2*k+1 and count(n,k)==4**k,record)
            elif kind=='product':
                _,k,c,e,h,s,a,y,b,N=record
                check(N*c==2*B and c in (1,2),k)
                x=c*(1+(a<<b))
                check(zeros(q*x-1,k,e+h+s),('residue',k,c))
                u,v,t,limit=price(N,b,a,s)
                check(u==a and v==y and t>limit,('reject',k,c))
                _,_,t0,_=price(N,b,a,s-1)
                check(t0<=limit,('first crossing',k,c))
                if k==1023 and c==1:
                    check((e+h+s,b,s)==(764,487,253),'large control')
                    check((u.bit_length(),v.bit_length(),t0.bit_length(),
                           limit.bit_length(),t.bit_length())==(253,246,491,496,498),'widths')
                    print('1023 product widths at 252, budget, 253:',t0.bit_length(),limit.bit_length(),t.bit_length())
                    check(N==lcm(*range(1,1024))//256,'LCM')
            else:
                raise ValueError(kind)
    for s in range(3):
        u,v,t,lim=price(117,3,3,s)
        check((t>lim)==(s==2),s)
    check(117==9*13,'real product')
    print('PASS direct factorial counts and independent cofactor residues',dict(tally))


if __name__=='__main__':
    certificates.check()
    seventeen()
    higher()
