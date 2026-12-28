"""Join the two observations at the same integer, and keep the first matching predecessor."""
import struct,sys
from gold import reading
from lattice import sectors,primitive
from measure import compare,need
L=65535
def trace(kind,m):
    # The scan may skip an empty index. It never renumbers a later step.
    bank=sectors(L);seen={};first=None;found=0;out=bytearray()
    for n,p in enumerate(bank[1:],1):
        code=-1
        if p:
            live=reading(n,m)
            token=()if kind==106 else len(p)if kind==107 else tuple(primitive(x)for x in p)
            key=live,token;code=seen.get(key,0)
            if not code:seen[key]=n
            else:
                found+=1
                if first is None:
                    first=dict(left=code,right=n,spoke=live[0],gap=live[1],earlier=bank[code],later=p)
        out.extend(struct.pack('<i',code))
    need(first is not None,'increase comparison range')
    return bytes(out),dict(scale=m,first=first,duplicates=found,kept=len(seen))
def run(kind):
    jobs=[];rows=[]
    for m in [1,3,6,10,17,42,87,100,1000,10000]:
        raw,d=trace(kind,m);jobs.append((f'F{kind}.{m}\n'.encode(),raw));rows.append(d)
    hit=rows[-2]['first'];x=hit['left'];y=hit['right']
    need((x,y)=={106:(151,4332),107:(268,4449),108:(3025,20736)}[kind],'proof witness')
    offset=next(j for j in range(4)if (x>>(8*j))&255)
    return jobs,dict(limit=L,rows=rows),(8,4*(x-1)+offset,4*(y-1)+offset)
if __name__=='__main__':
    name=sys.argv[1];need(name in ('B106','B107','B108'),'choose B106 to B108')
    compare(name,'fusion.rs',['fusion.py','lattice.py','lattice.rs','gold.py','dial.rs'],*run(int(name[1:])))
