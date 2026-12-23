"""Independent integer examples and a bounded split table. No network or proof tools."""
from math import comb, isqrt, lcm, prod
from pathlib import Path
import json,sys

def require(check,reason):
    if not check:raise ArithmeticError(reason)

def depth(n):
    if not n:raise ValueError("zero has no finite depth")
    return (n & -n).bit_length()-1

def ways(n,k):
    # Integer recurrence, checked separately below using math.comb.
    term=total=1
    for j in range(1,k+1):
        term,rem=divmod(term*(n+1-j),j)
        require(rem==0,"nonintegral row")
        total+=term
    return total

def test_slopes():
    pairs=0
    opposite=0
    for t in range(1,10):
        q=2**(t+1)
        k=q-1
        sums={x:ways(q*x-1,k) for x in range(1,19)}
        require(sums[1]==2**k and sums[2]==4**k,"endpoints")
        if t<=6:
            for x,total in sums.items():
                require(total==sum(comb(q*x-1,j) for j in range(k+1)),"direct comparison")
        for x in sums:
            for y in range(1,x):
                det=y*sums[x]-x*sums[y]
                expected=3*t+depth(x)+depth(y)+depth(x-y)
                if (x-y)%2==0:
                    require(depth(det)==expected,(t,x,y))
                    pairs+=1
                elif depth(det)!=expected:
                    opposite+=1
    require(opposite>0,"missing contrast")
    return {"matchingPairs":pairs,"crossFailures":opposite}

def odd_lcm(k):
    # Sieve the largest odd prime powers. Pairwise multiplication avoids a long chain.
    sieve=bytearray([1])*(k+1)
    for p in range(2,isqrt(k)+1):
        if sieve[p]:sieve[p*p::p]=bytes((k-p*p)//p+1)
    powers=[]
    for p in range(3,k+1,2):
        if sieve[p]:
            power=p
            while power<=k//p:power*=p
            powers.append(power)
    while len(powers)>1:powers=[prod(powers[i:i+2]) for i in range(0,len(powers),2)]
    return prod(powers)

def price(k):
    d=max(0,(k//12).bit_length()-1)
    extra=sum(1+(j+1)//2 for j in range(d))
    require(extra==d+d**2//4,"price formula")
    return {"d":d,"gain":extra,"bits":2*k-6-extra}

def cuts(t):
    q=2**(t+1)
    k=q-1
    e=k-3*t
    R=2**e
    P=odd_lcm(k)
    if t<=10:require(P*2**t==lcm(*range(1,k+1)),"sieve")
    H,B=divmod(P,R)
    count=1+H//R
    require(P%2==B%2==1 and H*R+B==P,"split")
    if t>=5:require(H<R and count==1,"second digit")
    if 5<=t<=17:require(H<B,"Lean range")
    def describe(m):return {"bits":m.bit_length(),"exact":str(m) if m.bit_length()<144 else None}
    row={"t":t,"k":k,"e":e,"count":count,"width":q,
         "pool":describe(P),"bottom":describe(B),"upper":describe(H),"smaller":H<B,
         "status":"lean" if t<=17 else "survey",**price(k)}
    if t<=4:
        records=[]
        for i in range(count):
            r=B+i*R
            x,rem=divmod(P,r)
            valid=not rem and (x-1)%R==0 and ((x-1)//R)%2==1
            n=q*x-1
            item={"index":i,"r":r,"remainder":rem,"x":None if rem else x,"ok":valid}
            if valid:
                S=ways(n,k)
                require(S==sum(comb(n,j) for j in range(k+1)),"row")
                item.update(n=n,zeros=depth(S),power=S.bit_count()==1,ways=str(S))
            records.append(item)
        row["records"]=records
    else:
        row["live"]=H%B==0 and H//B%2==1
    return row

def make():
    rows=[cuts(t) for t in range(2,21)]
    require([r["count"] for r in rows[:3]]==[27,11,17],"small ledgers")
    winners=[[r["x"] for r in row["records"] if r["ok"]] for row in rows[:3]]
    require(winners[1:]==[[65],[]],"small multipliers")
    at15=next(x for x in rows[1]["records"] if x["ok"])
    require((at15["n"],at15["zeros"],at15["power"])==(1039,17,False),"false rival")
    require((rows[3]["bottom"]["exact"],rows[3]["upper"]["exact"])==
            ("39332467330881","65628995799"),"k=63")
    require(ways(23,3)==2048 and 2*lcm(1,2,3)%24!=0,"exception")
    require(ways(11,5)==1024 and price(5)["bits"]==4,"edge")
    for k in range(5,10000,2):
        p=price(k)
        require(2*k+1<2**p["bits"],"address")
    return {"rows":rows,**test_slopes()}

if __name__=="__main__":
    data=make()
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("cells.json")
    blob=(json.dumps(data,indent=2)+"\n").encode()
    if not path.is_file():
        with path.open('xb') as f:f.write(blob)
    require(path.read_bytes()==blob,"saved data disagree")
    for r in data["rows"]:
        print(r["status"],r["t"],r["k"],r["e"],r["bottom"]["bits"],r["upper"]["bits"],r["smaller"])
    print("PASS",data["matchingPairs"],"same-parity comparisons.",
          data["crossFailures"],"mixed-parity failures out of",9*81)
