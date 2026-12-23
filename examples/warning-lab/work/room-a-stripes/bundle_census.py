"""Propose short local polynomial certificates for every k through 2048.
Run without options to replay. The optional --emit creates new Lean
certificate files with exclusive writes. The checked predictions and
the external census are not inputs to the proposal.
"""
import sys
from pathlib import Path
from local import Census
from compress import find, proposal, sample, valuation

HERE = Path(__file__).resolve().parent
BITS = (6,6,2,5,24)


def require(ok,why):
    if not ok:
        raise ArithmeticError(why)


def first_rows(k):
    if not k:
        return {(0,0):(0,0,0,0,0)}
    reader=Census(k,160)
    pieces={}
    def visit(a,d):
        require(d<=16,(k,a,d))
        deg,mu,last=reader.degree(a,d)
        def cost(c):
            return sum(d if j==a else min(d,valuation(a-j)) for j in range(c+1))+mu-d
        if k<12 and k<a+(1<<d) and deg<=1:
            v=cost(k)
            if deg:
                require(v>=d>=1,('linear',k,a,d,v))
                code=1+((sample(k,a,k)[0]>>v)&1)
            else:
                v,code=0,0
            pieces[a,d]=(k,v,code,0,0)
            return
        if k>=12 and d:
            for H in range(max(d,k.bit_length()),max(d,k.bit_length())+12):
                h=H-d
                for c in range(mu+h,min(k+1,a+(1<<d))):
                    v=cost(c)
                    if v<d:
                        continue
                    old=(c-a)//(1<<d)+last
                    if not old:
                        code=x=0
                    elif old==1 and c>=mu+2*h:
                        x=proposal(k,a,c,d,H)
                        if c<x<=k:
                            continue
                        code=1 if x%(2<<d)==a else 2
                    else:
                        continue
                    require(deg==(code!=0)+(k-a)//(1<<d)-(c-a)//(1<<d),'tally')
                    pieces[a,d]=(c,v,code,H,x)
                    return
        visit(a,d+1)
        visit(a+(1<<d),d+1)
    visit(0,0)
    return pieces


def pack(k):
    parts=first_rows(k) if k<64 else find(k)
    for (a,d),(c,v,code,H,x) in list(parts.items()):
        # When H=d the residue x does not reveal the next bit.
        # Read the actual constant of the low polynomial at the center.
        if code and H==d:
            parts[a,d]=(c,v,1+((sample(k,a,c)[0]>>v)&1),H,x)
    def visit(a,d):
        require(d<=16,('fuel',k,a,d))
        if (a,d) not in parts:
            l,n=visit(a,d+1)
            r,m=visit(a+(1<<d),d+1)
            return (l+(r<<n))<<1,1+n+m
        word,p=1,1
        for item,bits in zip(parts[a,d],BITS):
            require(0<=item<1<<bits,('field',k,a,d,item,bits))
            word += item<<p
            p+=bits
        return word,p
    value,size=visit(0,0)
    require(size==45*len(parts)-1 and value.bit_length()<=size,'tree')
    return value,parts


def block(lo,hi,table):
    out='def data'+str(lo)+' : List ℕ := [\n  '
    out+=',\n  '.join('0x'+format(table[k],'x') for k in range(lo,hi))
    out+=']\n\ntheorem c'+str(lo)+' : Covers '+str(lo)+' '+str(hi)+' :=\n'
    return out+'  checked (rows:=data'+str(lo)+') (by decide +kernel)\n'


def chunk(lo,hi,table):
    groups=list(range(lo,hi,16))
    body='\n'.join(block(a,min(a+16,hi),table) for a in groups)
    proof='c'+str(groups[-1])
    for a in reversed(groups[:-1]):
        proof='join c'+str(a)+' ('+proof+')'
    return ('import BundleCheck\n\n/- Arithmetic proposals from bundle_census.py. Every tree is checked in Lean. -/\n'
        'namespace Stripes.Bundle\nset_option maxHeartbeats 18000000\nset_option maxRecDepth 20000\n\n'+body+
        '\ntheorem batch'+str(lo)+' : Covers '+str(lo)+' '+str(hi)+' :=\n  '+proof+'\n\nend Stripes.Bundle\n')


def sources():
    table={}
    for k in (*range(2049),*range(6063,6107)):
        table[k]=pack(k)[0]
    bounds=[(a,min(a+256,2049)) for a in range(0,2048,256)]
    bounds[-1]=(1792,2049)
    for i,(a,b) in enumerate(bounds+[(6063,6107)]):
        yield HERE/f'BundleRows{i}.lean',chunk(a,b,table)


def main():
    if len(sys.argv)==2 and sys.argv[1].isdecimal():
        k=int(sys.argv[1])
        require(0<=k<=2048 or 6063<=k<=6106,'outside the two ranges')
        code,parts=pack(k)
        print(k,hex(code))
        print('address depth cutoff order layer last reserved')
        for label,row in sorted(parts.items()):
            print(*label,*row)
        return
    require(sys.argv[1:] in ([],['--emit']),'usage')
    generated=list(sources())
    if sys.argv[1:]:
        require(all(not f.exists() for f,_ in generated),'source already exists')
        for f,body in generated:
            with f.open('x',encoding='utf-8',newline='\n') as handle:
                handle.write(body)
    for f,body in generated:
        require(f.read_text()==body,('changed',f.name))
    print('2,049 census rows including 0 and 1. 44 later rows. Nine proposal modules.')


if __name__=='__main__':
    main()
