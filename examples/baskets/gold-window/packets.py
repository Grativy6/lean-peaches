"""Keep the ordered factor choices before merging destinations."""
from itertools import permutations,product
from collections import Counter
from math import prod
from measure import compare,need
from lattice import rep,sectors
import sys,struct
pairs={7:(2,1),13:(3,1),19:(3,2),31:(5,1)}
def travel(order,sign):
    a,b=1,0
    for k,p in enumerate(order):
        x,y=pairs[p]
        if sign>>k&1:x,y=x+y,-y
        a,b=a*x-b*y,a*y+b*x+b*y
    return rep((a,b))
def study():
    data=[];jobs=[]
    for factors in [(7,7),(7,13),(7,7,7),(7,7,13),(7,13,19),(7,7,7,7),(7,7,13,13),(7,13,31)]:
        n=prod(factors)
        rows=[];raw=bytearray()
        for order in sorted(set(permutations(factors))):
            for sign in range(1<<len(order)):
                a,b=travel(order,sign)
                need(a*a+a*b+b*b==n,'norm')
                rows.append([list(order),sign,a,b]);raw.extend(struct.pack('<HH',a,b))
        counts=Counter((a,b)for _,_,a,b in rows)
        need(sorted(counts)==sectors(10000)[n],'all directions')
        data.append(dict(n=n,counts=[[a,b,h]for(a,b),h in sorted(counts.items())],routes=rows))
        jobs.append((f'P{n}\n'.encode(),bytes(raw)))
    need(sorted(t[2]for t in data[0]['counts'])==[1,1,2]and
        sorted(t[2]for t in data[1]['counts'])==[2]*4,'two controls')
    return jobs,dict(cases=data),(0,0,4)
if __name__=='__main__':
    need(sys.argv[1]=='B105','B105')
    compare('B105','packets.rs',['packets.py','lattice.py'],*study())
