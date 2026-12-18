"""An obstruction at rank eight in the centered sign model.
Input is the list of finite-field survivors. Use integer Gram determinants.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import gcd
import sys
import numpy as np
import options as o
from columns import dot,diff,neg

def mul(x,y):
    a,b=x;c,d=y
    return (a*c+b*d,a*d+b*c+b*d)

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def scale(k,x):return (k*x[0],k*x[1])
O=(0,0)

def det(a,b,c,d,e,f):
    return add(diff(mul(a,diff(mul(d,f),mul(e,e))),mul(b,diff(mul(b,f),mul(c,e)))),mul(c,diff(mul(b,e),mul(c,d))))

def coplanar(G,J):
    return not any(det(G[i][i],G[i][j],G[i][k],G[j][j],G[j][k],G[k][k])!=O
                   for i,j,k in combinations(J,3))

def get_data(rows,selection,positions):
    # Floating-point inversion only proposes an integer witness.
    # Every inverse is certified by exact multiplication before use.
    x=rows[selection][:,:,positions].transpose(0,2,1)
    d=np.rint(abs(np.linalg.det(x))/128).astype(np.int64)
    inv=np.rint(np.linalg.inv(x)*d[:,None,None]*2).astype(np.int64)
    assert np.max(abs(inv))<=1000 and np.all(d>0)
    assert np.array_equal(x@inv,2*d[:,None,None]*np.eye(8,dtype=np.int64))
    return inv@o.D[positions],inv@rows[:,positions].T,2*d

def check(path):
    data=np.loadtxt(path,dtype=np.int64)
    stats=Counter()
    for j,(inds,mult) in enumerate(o.reps):
        selected=data[data[:,0]==j,1:]
        if len(selected)==0:continue
        vectors=o.w[inds]
        bases,forms,den=get_data(vectors,selected,o.piv(vectors))
        for M,Q,d in zip(bases,forms,den):
            d=int(d)
            G=[[dot(m,n) for n in M.tolist()] for m in M.tolist()]
            norms=[G[i][i] for i in range(8)]
            stats['filtered bases']+=1
            good={R for R in set(norms) if norms.count(R)>=2 and coplanar(G,[i for i in range(8) if norms[i]!=R])}
            if not good:continue
            stats['plane candidates']+=1
            for f in Q.T.tolist():
                # Ninth sign column equals sum_i (f_i / d) column_i.
                off=[i for i in range(8) if f[i]==0]
                on=[i for i in range(8) if f[i]]
                if len(off)<2 or len({norms[i] for i in off})!=1:continue
                R=norms[off[0]]
                if R not in good or not coplanar(G,on):continue
                stats['possible extensions']+=1
                if not on:raise ArithmeticError("empty dependence")
                # The prescribed inner products are measured with the new
                # vector in the same units as M. The dot constraint must
                # respect every linear relation among active columns.
                terms=[diff(scale(d*d,norms[i]),scale(d*d-f[i]*f[i],R)) for i in on]
                # For any one active column, the squared inner product
                # may not exceed the product of squared lengths.
                def nonnegative(x):
                    a,b=x;z=2*a+b
                    if b==0:return z>=0
                    if b>0:return z>=0 or z*z<5*b*b
                    return z>0 and z*z>5*b*b
                if any(not nonnegative(diff(scale((2*d*f[i])**2,mul(R,norms[i])),mul(t,t))) for i,t in zip(on,terms)):continue
                # In the Gram matrix of the active columns plus t, every
                # rational or K-linear dependence of the old columns must
                # continue into the column of prescribed products.
                def solve():
                    rows=[]
                    for i,val in zip(on,terms):
                        z=2*d*f[i]
                        rows.append([scale(z,(M[i,l].item(),M[i,l+3].item())) for l in range(3)]+[val])
                    k=0
                    for col in range(3):
                        j=next((i for i in range(k,len(rows)) if rows[i][col]!=O),None)
                        if j is None:continue
                        rows[j],rows[k]=rows[k],rows[j]
                        for l in range(k+1,len(rows)):
                            rows[l]=[diff(mul(x,rows[k][col]),mul(y,rows[l][col])) for x,y in zip(rows[l],rows[k])]
                        k+=1
                    return not any(r[-1]!=O for r in rows[k:])
                if not solve():continue
                raise ValueError((j,M,f,R))
    print(dict(stats))
if __name__=='__main__':
    if not __debug__:raise ValueError("Run with assertions")
    check(sys.argv[1])
