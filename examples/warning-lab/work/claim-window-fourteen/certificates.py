"""Reconstruct the finite tables. GP is unnecessary once the witnesses are given."""
from basis import *
G=json.loads((ROOT/'witnesses.json').read_bytes())
M=2**24
C=2**23
W=2**27
S=[int(x)for x in re.search(r'def seed4110.+?\!\[(.*?)\]',(ROOT/'Reach14.lean').read_text(),re.S).group(1).split(',')]
magic=pow(42567525,-1,2**4097)
rescale=pow(945,-1,2**4097)
def read(w):
    v=val(w)
    assert 0<=v<=4070
    c=(w>>v)%W
    e=0
    for b in range(24):
        if (pow(25,e,16<<b)-c*c)%(16<<b):e+=1<<b
    assert c%2 and w%(W<<v)==c<<v and pow(25,e,W)==c*c%W
    return v,e,c

def columns(x):return [r[j] for j in range(2)for r in x]
def solve(i,fix,extras,base):
    ix=[k for k in range(12)if k!=i]
    group=[columns([field[k]for k in ix]) for field in fix]
    A=list(map(list,zip(*group)))
    R=Lsolve(A)
    dmax=max(val(x.denominator) for r in R for x in r)
    assert dmax<=1
    H=[[mod(t*x,M)for x in r]for t,r in [(2,r) for r in R[:19]]+[(1<<dmax,R[-1])]]
    assert all(dot(r,s)%M==2*int(j==k) for j,r in enumerate(H)for k,s in enumerate(group))
    last=H[-1]
    compressed=[dot(last,columns(base[i]))%C]+[dot(last,columns([f[k] for k in ix]))%C for f in extras]
    mx=0; observed=[]
    for a,b,c,d,e in itertools.product(range(9),range(5),range(7),range(11),range(13)):
        p=(compressed[0]+compressed[1+a]+compressed[10+b]+compressed[15+c]+compressed[22+d]+compressed[33+e])%C
        assert p!=0, (i,a,b,c,d,e)
        if not p%2**22: observed.append((i,a,b,c,d,e,p))
        if val(p)>mx:mx=val(p);witness=(a,b,c,d,e)
    assert observed==([(3,2,4,1,7,3,4194304)] if i==3 else [])
    return [list(zip(r[:11],r[11:]))for r in H],compressed,mx


patches=[(u,v,e)for m,e,u,v in G[:19]]
corr=[(u,v,e)for m,e,u,v in G[19:]]
fix=[[read(ev(numerator(a),x)*rescale)for x in S]for a,_,_ in patches]
extra=[[read(ev(numerator(u),x)*rescale)for x in S]for u,_,_ in corr]
base=[[read((x-y)*magic)for y in S if x!=y]for x in S]
print('max',max(c[0] for row in fix+extra+base for c in row))
H,L,V=zip(*(solve(i,fix,extra,base) for i in range(12)))
print(V)
def correction(m,j,t):
 n,e,u,v=G[j]
 assert m==n
 a=intvec(mul(raw(u),[t,-1]+[0]*12))
 b=intvec(mul(raw(v),q(t)))
 assert all(x%m==0 for x in a+b)
 return ([x//m for x in a],[x//m for x in b])

def tree(entries):
 if not entries:return '0'
 i=len(entries)//2
 x0,value=entries[i]
 return '(if x < '+str(x0)+' then '+tree(entries[:i])+' else if x = '+str(x0)+' then '+str(value)+' else '+tree(entries[i+1:])+')'

def separator(i,row):
 data={}
 for a,b in itertools.product(range(9),range(5)):
    s=(row[0]+row[1+a]+row[10+b])%(2**22)
    flag=1 if (i,a,b)==(3,2,4) else 2
    assert data.get(s,flag)==flag
    data[s]=flag
 for c,d,e in itertools.product(range(7),range(11),range(13)):
    t=(-row[15+c]-row[22+d]-row[33+e])%(2**22)
    assert data.get(t,0)==int((i,c,d,e)==(3,1,7,3))
 return '(fun x : ℕ => '+tree(sorted(data.items()))+')'

def data():
 assert len(G)==64 and all(geom(u,v)==row(m<<e) for m,e,u,v in G)
 assert [m for m,e,u,v in G]==[1]*19+[243]*9+[25]*5+[49]*7+[11]*11+[13]*13
 assert all(x%8192==t and ev(P,x)%2**4110==0 for x,t in zip(S,endings())) and len(S)==12
 assert all(str(t) in (ROOT/'Read14.lean').read_text()for t in [magic,rescale])
 print('PASS 64 partners, 900 readings, 4560 fixed entries and 540540 nonzero pivots')
 prefix='noncomputable section\nnamespace Fourteen\nset_option maxRecDepth 18000\nset_option maxHeartbeats 12000000\n\n'
 out='import Read14\n'+prefix
 for n,ty,x in [
     ('fixed','K → Patch',patches),('corr','Fin 45 → Patch',corr),
     ('fixRead','K → H → Reading',fix),('corrRead','Fin 45 → H → Reading',extra),
     ('baseRead','H → L → Reading',base),('back','H → Back',list(H)),('codes','H → Fin 46 → ℕ',list(L))]:
    out+=decl(n,ty,x)
 save("Data14.lean",out+'end Fourteen\n')
 sep=',\n  '.join(separator(i,row) for i,row in enumerate(L))
 save("Separator14.lean",'import Data14\n'+prefix+'def classify : H → ℕ → ℕ :=\n  !['+sep+']\n\nend Fourteen\n')
 print('PASS 540 left and 12012 right entries, one shared class under 22 bits')
 for label,m,offset,period in [('3',243,19,9),('5',25,28,5),('7',49,33,7),('11',11,40,11),('13',13,51,13)]:
    table=[correction(m,offset+t%period,t)for t in range(m)]
    part=decl('adjust'+label,'Fin '+str(m)+' → Poly × Poly',table)
    save('Adjust'+label+'For14.lean','import Data14\n'+prefix+part+'end Fourteen\n')
 print('PASS 341 adjustments')
 produceBasis()

if __name__=='__main__':data()
