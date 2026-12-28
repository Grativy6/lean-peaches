"""Independent integer replay of the two lines and the low-bit cutoff."""
from collections import Counter
from math import comb


def require(ok,msg):
    if not ok:
        raise AssertionError(msg)


def end(k):
    if k == 1:
        return 6
    return max((55*k+248)//18,(43*k-20)//14)


def quiet(a,u):
    return 256*a*a*1024**a*121**u < comb(3*a,a)**2*27**a*12**u


def count(n,k):
    return sum(comb(n,j) for j in range(min(k,n)+1))


def exact(s):
    return s>0 and s&(s-1)==0


def audit():
    for k,n,expected in [(1,7,8),(2,90,4096),(3,23,2048)]:
        require(count(n,k)==expected and n>end(k) and exact(expected),(k,n))
    require(end(3)==22 and 55*3+249==18*23,'sharp boundary')
    require(end(957)==2937 and end(958)==2941,'join')
    require(quiet(959,64) and not quiet(959,65),'starting comparison')
    require(19**14*12>121*16**14,'14 steps')
    print("Beyond halfway the first line ends at 22 for k=3, and the count at 23 is 2,048.")
    hist=Counter()
    cases=0
    top=[]
    test=0
    for k in range(2,1201):
        stop=end(k)
        require(stop==3*k+13+max((k+14)//18,max(0,k-202)//14),('geometry',k))
        if k<958:
            require(stop==(55*k+248)//18,k)
        else:
            a=k+1
            u=64+(k-958)//14
            require(stop==3*a+u and 5*u<=a and quiet(a,u),('comparison',k))
        n=2*k+1
        # Start from the exact halfway sum and recompute the central term by math.comb.
        s=4**k
        edge=comb(n,k)
        if k<=45:
            require(count(n,k)==s,(n,k))
        for _ in range(n+1,stop+1):
            s=2*s-edge
            n+=1
            edge,rem=divmod(n*edge,n-k)
            require(not rem and not exact(s),('update',k,n))
            if k<=22 or (n==stop and k%100==0):
                require(count(n,k)==s,('direct',n,k))
                test+=1
            if k<958:
                # The second 1 seen from the right determines the cost at this row.
                nextBit=s&(s-1)
                bits=(nextBit&-nextBit).bit_length()
                hist[bits]+=1
                if bits>=30:
                    top.append((k,n,s%(1<<30)))
            cases+=1
    require(top==[(503,1239,(1<<29)+(1<<18))],top)
    require(sum(hist.values())==495632 and max(hist)==30,hist)
    print(f"PASS {cases:,} later rows at 2 through 1,200 changes. Also {test:,} direct partial sums.")
    print(f"PASS {sum(hist.values()):,} rows below the analytic crossover. One needs 30 bits.")
    print('Position of the second 1 counted from the right, starting at one')
    print(' '.join(f'{i}={hist[i]}' for i in sorted(hist)))
    print('Hardest (k,n,low thirty bits)',top[0])
    for k in [2,3,4,16,503,957,958,972,1200,2026]:
        print(f'k={k}  first={2*k+1}  original={3*(k+1)}  extended={end(k)}  resume={end(k)+1}')


if __name__=='__main__':
    audit()
