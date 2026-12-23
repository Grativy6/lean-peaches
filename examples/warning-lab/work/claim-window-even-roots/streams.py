"""Independent integer sqrt with remainder on Linux. Store only summaries, never the full words."""
import argparse
import ctypes as c
from ctypes.util import find_library
from hashlib import sha256
from math import factorial,isqrt
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent
HALVES=(9,10)

def base(m): return factorial(2*m)<<(6*m)

def need(x,msg):
    if not x:raise ValueError(msg)

def lib():
    path=find_library('gmp')
    if not path or c.sizeof(c.c_ulong)!=8:
        raise RuntimeError("This optional comparison expects 64-bit Linux with libgmp.")
    g=c.CDLL(path)
    # GMP mpz_t on this ABI consists of two ints followed by a pointer.
    P=c.c_void_p; U=c.c_ulong; S=c.c_size_t; I=c.c_int
    result={}
    for name,ret,args in [
        ('init',None,[P]),('clear',None,[P]),('set_str',I,[P,c.c_char_p,I]),
        ('mul_2exp',None,[P,P,U]),('sqrtrem',None,[P,P,P]),
        ('sizeinbase',S,[P,I]),('export',P,[P,c.POINTER(S),I,S,I,S,P]),
        ('add',None,[P,P,P]),('cmp',I,[P,P]),('mul',None,[P,P,P])]:
        func=getattr(g,'__gmpz_'+name)
        func.argtypes=args;func.restype=ret;result[name]=func
    return result

def root_word(api,m,j,d):
    nums=[(c.c_ulong*2)() for _ in range(4)]
    for z in nums:api['init'](z)
    A,y,r,v=nums
    try:
        need(api['set_str'](A,str(base(m)<<j).encode('ascii'),10)==0,'base')
        api['mul_2exp'](A,A,2*d)
        api['sqrtrem'](y,r,A)
        api['mul'](v,y,y);api['add'](v,v,r)
        need(api['cmp'](v,A)==0,"sqrt remainder")
        api['add'](v,y,y);need(api['cmp'](r,v)<=0,"sqrt upper bound")
        size=(api['sizeinbase'](y,2)+7)//8
        dest=(c.c_ubyte*size)()
        count=c.c_size_t()
        api['export'](dest,c.byref(count),1,1,1,0,y)
        need(count.value==size,"export size")
        return int.from_bytes(dest,'big'),sha256(dest).hexdigest()
    finally:
        for z in nums:api['clear'](z)

def survey(api,m,j):
    BITS=m*2**25+64
    for d in [0,1,17,255,4096,32768]:
        y,_=root_word(api,m,j,d)
        need(y==isqrt(base(m)<<(j+2*d)),"small root")
    x,digest=root_word(api,m,j,BITS)
    size=x.bit_length()
    # Each pass drops the high one of every remaining run. The
    # population count is the number of overlapping windows of that length.
    counts=[];f=x;last=0
    for _ in range(64):
        counts.append(f.bit_count())
        if not f:break
        last=f
        f=f&(f>>1)
    need(not f and counts[-1]==0,"unexpected long string")
    maximum=len(counts)-1
    controls=[]
    while last and len(controls)<8:
        i=last.bit_length()-1
        lo=max(0,min(size-96,i-((96-maximum)//2)))
        chunk=(x>>lo)&((1<<96)-1)
        need((x>>i)&((1<<maximum)-1)==(1<<maximum)-1,"window mismatch")
        controls.append(dict(low=i,offset=lo,bits=f'{chunk:096b}'))
        last^=1<<i
    need(maximum<64,"forbidden run")
    # Compare arbitrary bit positions to a separate Lean program.
    cuts=[0,1,128,8192,1048576,16777216,33554432,134217728,BITS-128]
    cuts+= [q['offset'] for q in controls]
    probes=[[n,str((x>>n)&((1<<96)-1))] for n in cuts]
    return dict(k=2*m,parity=j,bits=size,fraction=BITS,sha256=digest,maximum=maximum,
                counts=counts,excerpts=controls,probes=probes)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",type=Path,help="write a new summary")
    args=parser.parse_args()
    api=lib()
    words=[]
    for m,j in [(m,j) for m in HALVES for j in range(2)]:
        row=survey(api,m,j)
        print("stream",2*m,j,row['bits'],"bits, maximum",row["maximum"],"starts",
              [e["low"] for e in row["excerpts"]],row['sha256'],flush=True)
        words.append(row)
    if args.save:
        with args.save.open('x') as f:json.dump(words,f,indent=2);f.write('\n')
    if (ROOT/"words.json").exists():
        need(json.loads((ROOT/"words.json").read_bytes())==words,"word summary mismatch")
    print("PASS four square intervals, small reference roots and individual shifts")

if __name__=="__main__":main()
