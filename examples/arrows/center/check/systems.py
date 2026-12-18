from options import *
from math import lcm
from fractions import Fraction
import itertools as it
def reps7(fname):
 rows=[]
 for code in np.loadtxt(fname,dtype=int):
    if len(code)==11:
        i,r,ok,x,*u=code
        inds=R7[i][0]
        rows.append([inds[j] for j in u+[x]])
    else:
        i,*u=code
        rows.append([R7[i][0][j] for j in u])
 a=np.array(rows,dtype=int)
 b=np.sort(a,axis=1)
 out=set(map(tuple,b))
 classes=[]
 # Each hit need only have one representative in its own orbit.
 while out:
    t=out.pop()
    classes.append(t)
    out.difference_update(map(tuple,np.sort(syms[:,t],axis=1)))
 return sorted(classes)

def sparse7(fname):
 C=list(colors())
 # Label y positions all the same support, row order inside each class is irrelevant.
 for row in np.loadtxt(fname,dtype=int):
    j,*ix=row
    n,A,k=C[j-6]
    sub=A[ix]
    y=sum(i>=len(A)-k for i in ix)
    yield sub,y

def base6():
    for t,_,s,A in r6gen():
        nums=np.linalg.solve(s[:,:6],np.c_[A,-s[:,6:]])
        v=np.vstack((nums,np.c_[np.zeros((2,6)),np.eye(2)]))
        n=np.rint(v*4).astype(np.int64)
        assert np.array_equal(s@n,np.c_[4*A,np.zeros((6,2),int)])
        assert np.array_equal(n[6:],4*np.eye(8,dtype=int)[6:])
        yield n
def r6gen():
    ind=np.array([[list(forms).index(j[k]) for k in forms] for j in syms])
    seen=set()
    for ix in combinations_with_replacement(range(12),8):
        if ix in seen or len(set(ix))<6:continue
        orbit=set(tuple(x) for x in np.sort(ind[:,ix],axis=1))
        seen.update(orbit)
        S=w[[forms[i] for i in ix]].T
        cols=[]
        for j in range(8):
            if len(piv(S[:,cols+[j]].T))>len(cols):cols.append(j)
        if len(cols)!=6:continue
        S=S[base][:,cols+[i for i in range(8) if i not in cols]]
        yield ix,len(orbit),S,D[base]

def param(ss,r):
    ix=piv(ss.T)
    if len(ix)!=r:return
    order=ix+[l for l in range(len(ss)) if l not in ix]
    S=ss[order].T
    rows=piv(S.T[:r])
    f=S[rows]
    # reconstruct and check a rational inverse, independent of approximation
    a=np.linalg.solve(f[:,:r],np.c_[D[rows],-f[:,r:]])
    a=np.vstack([a,np.c_[np.zeros((len(ss)-r,6)),np.eye(len(ss)-r)]])
    den=lcm(*[Fraction(float(x)).limit_denominator(4096).denominator for x in a.ravel()])
    assert 0<den<=4096
    m=np.rint(den*a).astype(np.int64)
    assert np.array_equal(S@m,np.c_[den*D,np.zeros((10,len(ss)-r),int)])
    assert np.array_equal(m[r:,6:],den*np.eye(len(ss)-r,dtype=int))
    return m[np.argsort(order)]

def sq(a):
    x=a[:,:3];y=a[:,3:6]
    return np.stack(((x*x+y*y).sum(1),((2*x+y)*y).sum(1)),axis=1)
def over1(a,exempt=False):
    # The last column is the coefficient of the movable arrow, not a seat.
    v=[tuple(t)for t in sq(a[a[:,6]==0])]
    if (0,0) in v:return False
    return not v or len(v)-max(Counter(v).values())<=int(exempt)
def split(m):
    a=np.c_[m,np.zeros(len(m),int)]
    for j in range(len(m)):
        b=np.vstack((a,np.zeros(7,int)))
        b[j,-1]=-1;b[-1,-1]=1
        yield b

def pack(run):
    run=Path(run)
    sets=Counter()
    def put(kind,family,mask,tag):
        # kind 0 all equal, 1 at most one exceptional, 2 fixed
        n=len(family)
        if kind!=2 and not over1(family,kind==1):return
        if kind==2:
            cnt=Counter(map(tuple,sq(family)))
            if (0,0) in cnt or max(cnt.values())<n-(mask==0):return
            family=np.c_[family,np.zeros(n,int)]
        assert n in (6,7,8) and mask < (1<<n)-1
        assert not (n==8 and mask!=0)
        assert np.max(abs(family).sum(axis=0))<=64
        print(kind,n,mask,*family.ravel(),file=out)
        sets[tag]+=1
    sparse=list(colors())
    with (run/'lists.in').open('w') as out:
        for ix in reps7(run/'glob7.tmp'):
            sub=w[list(ix)]
            put(0,param(sub,7),0,'midpoint 7')
        for ix in reps7(run/'full.tmp'):
            m=param(w[list(ix)],7)
            put(2,m,0,'signed 7 fixed')
            if np.all(sq(m)==sq(m)[0]):put(2,m,-1,'omissions 7 fixed')
        for s,y in sparse7(run/'sparse.tmp'):
            put(2,param(s,7),((1<<y)-1)<<(7-y),'sparse 7 fixed')
        for ix in combinations(list(forms),6):
            m=param(w[list(ix)],6)
            if m is None:continue
            put(2,m,-1,'omissions 6 fixed')
            for b in split(m):
                put(1,b,0,'signed 7 split')
                put(0,b,-1,'omissions 7 split')
        # With no omissions distinct rows need only six equal norms.
        for ix in combinations(list(forms),7):
            m=param(w[list(ix)],6)
            if m is not None:
                put(1,m,0,'signed 7 distinct')
                put(0,m,-1,'omissions 7 distinct')
        for r,sparse_cols,num in sparse:
            if r!=6:continue
            d=len(sparse_cols)
            for n in [6,7]:
                for j in combinations_with_replacement(range(d),n):
                    if j[-1]<d-num or len(set(j))<6:continue
                    mask=sum(1<<i for i,v in enumerate(j) if v>=d-num)
                    m=param(sparse_cols[list(j)],6)
                    if m is not None:put(2 if n==6 else 0,m,mask,'sparse '+str(n)+' rank six')
    print(sets, sum(sets.values()))
