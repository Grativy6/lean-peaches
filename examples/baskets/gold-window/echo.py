"""Follow the single-packet 4^k family exactly, including steps too large to plot."""
from measure import compare,need
from gold import reading
import sys,struct
def run():
    jobs=[];cases=[];fib=[0,1]
    for _ in range(32):fib.append(fib[-1]+fib[-2])
    for m in [1,10,100,1000,10000]:
        seen={};first=None;out=bytearray()
        for k in range(513):
            s=reading(4**k,m)
            out.extend(struct.pack('<Bh',*s))
            if s in seen and first is None:first=[seen[s],k,*s]
            seen.setdefault(s,k)
        need(first is not None,'extend exponents')
        path=[(k,fib[k],*reading(fib[k]**2,m))for k in range(1,32)]
        for k,u,j,r in path:out.extend(struct.pack('<Bh',j,r))
        jobs.append((f'E{m}\n'.encode(),bytes(out)))
        cases.append(dict(scale=m,first=first,fib=path))
    need(cases[2]['first'][:2]==[42,46]and cases[-1]['first'][:2]==[9,504],'long controls')
    return jobs,dict(cases=cases,through=512),(2,0,3)
if __name__=='__main__':
    need(sys.argv[1]=='B109','B109')
    compare('B109','echo.rs',['echo.py','gold.py','dial.rs'],*run())
