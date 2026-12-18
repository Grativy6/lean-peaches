"""Prepare the nine-column rank-six families of D, including repeated columns."""
import numpy as np
import itertools as it
import options as o

def make(out):
    for j in range(10):
        assert len(o.piv(np.delete(o.D,j,axis=0).T))==6
    perm=np.array([[o.forms.index(s[t]) for t in o.forms] for s in o.syms])
    seen=set()
    total=0
    for ix in it.combinations_with_replacement(range(12),9):
        if ix in seen or len(set(ix))<6:continue
        seen.update(tuple(v) for v in np.sort(perm[:,ix],axis=1))
        S=o.w[[o.forms[i] for i in ix]].T
        piv=o.piv(S)
        if len(piv)<6:continue
        assert len(piv)==6
        S=S[:,piv+[j for j in range(9) if j not in piv]]
        Q=np.linalg.solve(S[o.base,:6],np.c_[o.D[o.base],-S[o.base,6:]])
        M=np.rint(2*Q).astype(np.int64)
        M=np.vstack((M,2*np.eye(9,dtype=np.int64)[6:]))
        assert abs(M).max()<500 and np.array_equal(S@M,np.c_[2*o.D,np.zeros((10,3),int)])
        def square(v):
            a,b=v[:3],v[3:6]
            return (a@a+b@b,2*a@b+b@b)
        if len({square(v) for v in M if not v[6:].any()})>1:continue
        assert abs(M).sum(0).max()<=16
        print(total,*M.ravel(),file=out)
        total+=1
    assert total==546
if __name__=="__main__":
    import sys
    make(sys.stdout)
