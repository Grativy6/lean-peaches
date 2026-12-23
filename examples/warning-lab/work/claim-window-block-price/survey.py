"""Exact finite checks of the desk examples. No Lean output is used for the computations."""
from fractions import Fraction as F
from pathlib import Path
from math import comb, gcd
import json

root=Path(__file__).resolve().parent
def require(test,message):
    if not test:raise ValueError(message)
def write(f,data):
    p=root/f
    if p.exists():require(p.read_bytes()==data,"Changed "+f)
    else:
        with p.open("xb") as out:out.write(data)

def slope(q,a,B,N,d,x):
    return 0<q<=B and gcd(q,a)==1 and B*abs(q*N-a*d*x*x)<=d*x*x
def bias(N,d,x):return F(2*(N%(d*x)),d*x)-1

def check_starts():
    q,a,B,d=17,7,42,1
    center=B*a*q*q
    N=a*center**2//q
    require(N==2972620476 and q*N==a*center**2, "centre")
    # Any passing x has x^2 between B*q*N/(a*B+1) and B*q*N/(a*B-1).
    cut=86000
    require((B*a-1)*cut**2>B*q*N,"tail")
    starts=[x for x in range(1,cut) if slope(q,a,B,N,d,x)]
    lo,hi=starts[0],starts[-1]
    require(starts==list(range(84822,85111)) and len(starts)==q*q,"span")
    require(B**3*N<=d*lo**3,"curvature")
    plans=[starts[i::q] for i in range(q)]
    require(all(len(p)==17 and all(x+q<=y for x,y in zip(p,p[1:])) for p in plans),"conflict")
    require(sorted(x for p in plans for x in p)==starts,"coverage")
    sums=[]
    for x in starts:
        r=x-lo
        require(plans[r%q][r//q]==x,"decoder")
        sums.append(sum(bias(N,d,x+t) for t in range(q)))
    require(max(map(abs,sums))<=F(1181,1000)<9,"bound")
    require((len(plans[0])-1).bit_length()==5 and (len(starts)-1).bit_length()==9,"information")
    print("PASS 289 exact blocks, 17 phases, first and last, both adjacent failures, no gaps")
    print("Largest absolute bias",float(max(map(abs,sums))))
    return dict(N=N,q=q,a=a,B=B,lo=lo,hi=hi,peak=max(range(len(starts)),key=lambda i:abs(sums[i])),
                sums=[str(r) for r in sums])

def totients():
    # Small independent check of the sieve including off-diagonal terms.
    z=128
    mu=[0,1]+[0]*(z-1)
    phi=[0]*(z+1)
    for i in range(1,z+1):
        phi[i]=sum(gcd(i,j)==1 for j in range(1,i+1))
        if i>1:mu[i]=-sum(mu[d] for d in range(1,i) if i%d==0)
    for n in [1,2,3,4,8,16,17,32,42,64,128]:
        r=range(1,n+1)
        M=sum(F(mu[i]**2,phi[i]) for i in r)
        harmonic=sum(F(1,i) for i in r)
        w={a:sum(F(mu[i]*mu[i//a],phi[i]) for i in range(a,n+1,a)) for a in r}
        require(w[1]==M>=harmonic and 3*M>=2*(n.bit_length()-1),"mass")
        require(sum(w[a]*w[b]*gcd(a,b) for a in r for b in r)==M,"quadratic sum")
        require(sum(a*abs(w[a]) for a in r)<=2*n.bit_length()*n,"error fee")
    print("PASS sieve mass, main term and absolute fees at 11 cutoffs")

def bands():
    for s in range(128):
        L=s+8
        W=1<<L
        h=3*s+22
        E=(2*(9*L+1)*W**9)**2
        require(6*L==2*(h+2) and E<=W**20 and 4*(1<<h)==W**3,"scale")
        for k in [W**84,(2*W)**84-1]:
            n=(1<<s)**2*k*k
            require(k**85<(2**18*n)**42,"power")
            require(k.bit_length() in (84*L+1,84*(L+1)),"tier")
    for t in range(1,1025):
        s=(t.bit_length()-1)//2+1
        require(4**(s-1)<=t<4**s,"step")
    k=2**924
    b=k.to_bytes(116,"big")
    require(k.bit_length()==925 and (k-1).bit_length()==924 and b==bytes([16])+bytes(115),"index")
    require((k-1).to_bytes(116,"big")==bytes([15])+bytes([255])*115,"same bytes")
    require(2*k+1==2**925+1 and 17*k*k<64*k*k,"end")
    write("k17.bin",b)
    print("PASS 256 tier edges, 1,024 multipliers, both sides of 2^924, 116 bytes")

def warnings():
    hits=[]
    for k in range(1,43):
        for n in range(k+1,201):
            v=sum(comb(n,i) for i in range(k+1))
            if v&(v-1)==0:
                require((v-1).bit_length()+1==v.bit_length(),"extra bit")
                if n!=2*k+1:hits.append((k,n))
    require(hits==[(1,7),(1,15),(1,31),(1,63),(1,127),(2,90),(3,23)],"known hits")
    print("PASS k from 1 to 42, n through 200. Outside halfway",hits)

if __name__=="__main__":
    data=check_starts()
    totients()
    bands()
    warnings()
    write("cells.json",(json.dumps(data,indent=1)+"\n").encode())
