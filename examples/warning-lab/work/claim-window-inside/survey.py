"""Independent integer checks of the small inputs on the three pages."""
from pathlib import Path
from math import comb, gcd, lcm, prod
import json

root=Path(__file__).resolve().parent
def need(ex,msg):
    if not ex:raise ValueError(msg)
def S(n,k):
    return sum(comb(n,i) for i in range(k+1))
def paired(n,k):
    return sum(comb(n+1,i) for i in range(2-k%2,k+1,2))
def scale(k):
    return lcm(*range(2-k%2,k+1,2))
def price(n,k):
    return (n+1)//gcd(n+1,S(n,k)-(1-k%2))
def primes(k):
    return [p for p in range(2,k+1) if all(p%d for d in range(2,p))]
def nextpow(p,k):
    q=p
    while q<=k:q*=p
    return q
def make_row(k,d,start):
    # One constructive witness in the requested interval.
    D=scale(k)
    z,w=0,1
    for p in primes(k):
        if D%p:continue
        q=nextpow(p,k)
        P=1
        while d%(p*P)==0:P*=p
        y=1 if P==1 else next(i for i in range(2-k%2,k+1,2) if i%P==0)
        z=(z+w*(((y-z)*pow(w,-1,q))%q))%(w*q)
        w*=q
    n=start+(z-start-1)%w
    need(start<=n<start+w and price(n,k)==d,(n,k,d))
    return w,n
def pairs():
    D=scale(16)
    L=lcm(*range(1,17))
    result=[c for c in range(1,D) if L%c==0 and D%(c+1)==0]
    need(result==[1,2,3,4,5,6,7,9,11,13,14,15,20,39,55,104],"list")
    need(S(20,16)==1047225,"small")
    need(S(104,16)-2==587512*793343*6918389,"104")
    screens=[]
    for c,small,b,p in [(39,76,1218083957,19),(55,2865,16771074169,29)]:
        need(S(c,16)-2==small*b,"constant")
        need(b<16775000*1000 and all(b%i for i in range(2,1000)),"cofactor")
        column=[S(i,16)%p for i in range(p)]
        target=pow(2,b,p)
        need(target not in column,"unexpected row")
        need(all(S(i,16)%p==column[i%p] for i in range(3000)),"residue")
        screens.append(dict(c=c,small=small,b=b,p=p,values=column,target=target))
        print("PASS",c,"exponent",b,"requires",target,"mod",p,"missing from",sorted(set(column)))
    need(S(33,16)==2**32 and price(33,16)==2,"halfway")
    need(S(23,3)==2**11 and S(90,2)==2**12,"controls")
    print("PASS 16 neighboring pairs, count factorizations and 3 known hits")
    return dict(left=result,screens=screens,amount={str(c):str(S(c,16)) for c in result})
def prices():
    D=scale(16)
    divs=[i for i in range(1,D+1) if D%i==0]
    first={}
    for n in range(34,10920):
        first.setdefault(price(n,16),n)
    need(D==1680 and len(divs)==40 and sorted(first)==divs,"coverage")
    need(first[1680]==3359 and price(1679,16)==336 and first[840]==10919,"delays")
    rows=[]
    for d in divs:
        w,n=make_row(16,d,34)
        need(w==1058400,"window")
        rows.append([d,first[d],n])
    print("PASS all 40 divisors, first examples after 33 through 10919 and all interval witnesses")
    return rows
def local():
    checked=0
    for k in range(33):
        for d in {1,scale(k),*[p for p in primes(k) if scale(k)%p==0]}:
            make_row(k,d,1234567+k)
        for n in range(251):
            need(paired(n,k)+1-k%2==S(n,k) and scale(k)%price(n,k)==0,"pair")
            for p in primes(31):
                P=p
                while (n+1)%P==0:
                    h=(n+1)//P
                    total=sum(comb(h,j) for j in range(1,k//P+1) if P*j%2==k%2)
                    need((total-paired(n,k))%p==0,"local")
                    checked+=1
                    P*=p
    print("PASS 8283 direct sums and",checked,"local prime-power readings including 2")
def compare():
    table=[(5*pow(2,b,33))%33 for b in range(10)]
    need(table==[5,10,20,7,14,28,23,13,26,19],"clock")
    for t in range(1,100):
        for k in range(11,27,2):
            value=S(99*t-1,k)
            need(value%33==20*t%33,"both")
            for b in range(30):
                need((pow(2,b,33)==value%33)==(t%33==table[b%10]),"shared exponent")
    need(lcm(*range(1,18))//2%99==0,"old test")
    need(S(98,17)%3==2 and S(98,17)%11==9,"different answers")
    need(S(494,17)%33==1 and S(494,17).bit_count()>1,"matching counterexample")
    print("PASS all 23760 joint readings for 8 allowances, 99 multipliers, 30 exponents")
    return table

if __name__=="__main__":
    local()
    out=pairs()
    out.update(prices=prices(),clock=compare())
    result=(json.dumps(out,indent=1)+"\n").encode()
    f=root/"cells.json"
    if not f.is_file():
        with f.open("xb") as g:g.write(result)
    need(f.read_bytes()==result,"different display record")
