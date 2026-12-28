"""Nearest integer by direct integer square root. Each step starts at one unless specified."""
import struct,sys
from math import isqrt
from measure import compare,need
def near(n):return (isqrt(180*n*n)+1)//2
def reading(n,m):
    x=near(n)
    return ((9*n-x)%6,m*x-near(m*n))
def first(m,sector,bound=None):
    seen={}
    for i in range(1,(bound or (6*(m+1)+1))+1):
        v=reading(i,m);key=v if sector else v[1]
        if key in seen:return [seen[key],i,*v]
        seen[key]=i
    return [0,0,0,0]
def scale_test():
    jobs=[];rows=[]
    for m in [1,3,5,6,10,87,100,1000,10000]:
        keys=[first(m,False),first(m,True)]
        traces=b''.join(struct.pack('<Bh',*reading(n,m))for n in range(1,keys[1][1]+1))
        jobs.append((f'D{m}\n'.encode(),struct.pack('<II',*keys[0][:2])+traces))
        rows.append(dict(scale=m,without=keys[0],withSpoke=keys[1]))
    need(rows[-2]['withSpoke']==[3,4184,1,-125],'orientation')
    return jobs,dict(cases=rows), (7,8,11)
def horizons():
    # All larger scales satisfy the exact gap certificate. Store the least repeat for each lower scale.
    D=10**12;N=4449
    nearGap=min((min(a,6*D-a),i)for i in range(1,N)for a in [2291796067500*i%(6*D)])
    stop=(D+nearGap[0]-N-1)//(nearGap[0]-N)
    need(nearGap==(641782500,4181)and stop==1559,'uniform cut')
    rows=[first(m,True,N)[:2]for m in range(1,stop)]
    heights=[]
    for n in [17,23,24,25,42,91,144,233,377,378,4183,4184,4449]:
        bad={i+1 for i,r in enumerate(rows)if 0<r[1]<=n}
        heights.append([n,next(q for q in range(1,stop+1)if q not in bad),max(bad,default=0)+1])
    need([17,3,3]in heights and[377,87,87]in heights and[24,5,7]in heights,'windows')
    out=b''.join(struct.pack('<HH',*r)for r in rows)
    return [(b'H\n',out)],dict(bound=N,scale=stop,nearest=nearGap,limits=heights,first=rows),(0,18,22)
if __name__=='__main__':
    name=sys.argv[1];need(name in ['B102','B103'],'choose B102 or B103')
    compare(name,'gold.rs',['gold.py','dial.rs'],*(scale_test()if name=='B102'else horizons()))
