"""Cross the five original Rust readers with alternative exact questions."""
from grid import *
from contrast import raw,inside
from functools import lru_cache
from itertools import combinations,product
import argparse,subprocess,os,sys,struct
from tempfile import TemporaryDirectory
def digest(x):return hashlib.sha256(x).hexdigest()
def folder(b):return kit/stems[b]
def reader(b):return next((folder(b)/'reader').glob('*.rs'))
def inputs(b):
    d=folder(b)
    files=[here/t for t in ('compare.py','grid.py','contrast.py')]+[reader(b)]
    if b==86:files.extend([d/'reader/Cargo.lock',d/'reader/Cargo.toml',d/'examples/anchors.json'])
    if b==87:files.append(d/'examples/stencils.json')
    return files
def archive(rows):return b''.join(struct.pack('<q',r)for r in rows)
def prices(b):
    # Scan each y threshold once. On the parent obtain the last lower column by an integer square root.
    # At a fixed vertex the rival sign is affine in the additive shift of its constant.
    sites=[];out=bytearray();d0=-10000000;d1=10000000;neg=pos=None
    def ranges():
        if b==83:
            for n in range(7):
                k=10**n;d=10**(6-n)
                l=(-86620651*k-500000)//1000000-1;h=(-86168726*k+500000)//1000000
                for j in range(l,h+1):yield n,j,(2*j+1)*d,d
        elif b==84:
            for j in range(-173241303,-172337450):yield 6,j,j,1
        else:
            for j in range(B+1,T+1):yield 6,j,j,1
    c=EARLY if b==83 else LATE
    for n,j,y,d in ranges():
        i=root(y)
        if b==83:
            first=(i-d)//(2*d)
            x=(2*first+1)*d;step=2*d
        else:first=i;x=i;step=1
        need(value(H,x,y)<0<value(H,x+step,y),'wrong root')
        if b==85:
            stop=min(R,max(L,i))-L
            size=len(out)-(y-1-B)
            need(stop>=size,'reversed crossing')
            out.extend(bytes(stop-size));out.append(1)
        else:out.extend(struct.pack('<q',first))
        # The next columns still have the strict exterior signs for every tested shift.
        need(value(c,x-step,y)<-d1*G**2 and value(c,x+2*step,y)>-d0*G**2,'beyond adjacent column')
        for t,sg in [(x,-1),(x+step,1)]:
            if b==85 and not L<t<=R:continue
            v=value(c,t,y)
            need(v*sg>0,'unshifted failure')
            # strict signs at t. A positive vertex constrains the lower limit, negative the upper.
            gap=sg*v
            if sg>0 and (neg is None or gap<neg[0]):neg=gap,n,t,y
            if sg<0 and (pos is None or gap<pos[0]):pos=gap,n,t,y
            if gap<=d1*G*G:
                sites.append((n,j,first,t,y,v,sg))
    if b==85:
        out.extend(bytes((T-B+R-L)-len(out)))
        need(len(out)==3113560 and out.count(1)==903848,'event length')
    else:need(len(out)//8=={83:502160,84:903853}[b],'row length')
    limits=[max(d0,-((neg[0]-1)//G**2)),min(d1,(pos[0]-1)//G**2)]
    def answer(delta):
        for n,j,i,x,y,v,sg in sites:
            a=v+delta*G*G
            if sg*a>0:continue
            if b==85:
                # One-based first differing event. Recheck that this really is an adjacent exchange.
                k=x-L+y-B-1
                need(out[k-1:k+1]==(bytes([1,0])if sg>0 else bytes([0,1])),'not consecutive')
                return failure(f'different {k} {x} {y}')
            if not a:return failure('vertex')
            extra=f'{n} 'if b==83 else ''
            return failure(f'mismatch {extra}{j} {i} {i+sg}')
        return 0,bytes(out),b''
    ticks=sorted({d0,d1,-3000000,-2000000,0,1,-1,*[k+j for k in limits for j in [-1,0,1]if d0<=k+j<=d1]})
    jobs=[(str(k).encode(),answer(k))for k in ticks]
    need(all((lo==0)==(limits[0]<=k<=limits[1])for k,(_, (lo,_,_))in zip(ticks,jobs)),'shift band')
    bad=[b'',b'0.1',b'x',b'10000001',b'-10000001',b'0'*65,b'\xff']
    for s in bad:
        msg=('size'if b==85 else'input')if len(s)>64 or s==b'\xff'else ('range'if b==85 else'constant')if s[-4:]==b'0001'else'integer'
        jobs.append((s,failure(msg)))
    return jobs,dict(unit='events'if b==85 else'rows',size=len(out)if b==85 else len(out)//8,raw=digest(out),lower=neg,upper=pos,
                     interval=limits,trials=[[k,a[0],a[2].decode().strip()]for k,(_,a)in zip(ticks,jobs)])
def failure(label):return 2,b'',(label+'\n').encode()
def schedules():
    events=read(folder(86)/'examples/anchors.json')
    scale=events['scale'];tests=[];head=[]
    for m in (1,4,5,6,7,13,17,25,49,101):
        for n in (0,1,5,6,7,8,9,10,11,12,13,15):
            times=[Q(i,max(1,m-1))for i in range(m)]
            tests.append((n,times))
            if n>=7 and m>=5:
                anchor=[Q(t,scale)for t in events['clocks'][n-7]] if n<12 else [Q(i,4)for i in range(5)]
                extended=set(anchor)
                for i in range(2*m):
                    if len(extended)>=m:break
                    extended.add(Q(i,2*m))
                tests.append((n,sorted(extended)))
    jobs=[]
    for j,(n,ts)in enumerate(tests):
        need(len(ts)==len(set(ts))and ts==sorted(ts),'test order')
        def msg(mult):
            return ''.join(f'{n} {a.numerator*mult} {a.denominator*mult}\n'for a in ts).encode()
        val=[]
        for t in ts:
            x,y,d=raw(t.numerator,t.denominator)
            need(not any(2*z*10**n%d==0 and 2*z*10**n//d%2 for z in (x,y)),'tie')
            val.append((inside(x,d,n),inside(y,d,n)))
        expected=''.join(f'{x} {y}\n' for x,y in val).encode()
        jobs.append((msg(1),(0,expected,b'')))
        if j%7==0:jobs.append((msg(19*10**21),(0,expected,b'')))
        if n in [7,15]and len(ts)==5:head.append([n,*val[2]])
    for t in ['','-1 0 1','3 0 2\n3 0 1','2 0 1\n2 0 1','1 1 2\n2 1 1','7 1 0','6 2 1','7 -1 1','16 0 1','2 1 2 3','x','4 1','9'*16385]:
        jobs.append((t.encode(),None))
    return jobs,dict(schedules=len(tests),printed=sum(a[1].count(b'\n')for _,a in jobs if a),middle=head)
def tri(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
@lru_cache(maxsize=50000)
def rank(pts):
    # Use incidence only. A line carrying four points fixes one whole linear factor.
    n=len(pts)
    if n<=3:return n
    best=2
    for x,y in combinations(pts,2):
        best=max(best,sum(tri(x,y,z)==0 for z in pts))
        if best>=4:return 3+n-best
    if n<6:return n
    # The first four have two independent products vanishing there.
    # Use whichever two of the three pair partitions work. Rank six requires a minor.
    a,b,c,d,p,q=pts
    def evaluate(z):
        return tri(a,b,z)*tri(c,d,z),tri(a,c,z)*tri(b,d,z),tri(a,d,z)*tri(b,c,z)
    r,s=evaluate(p),evaluate(q)
    return 6 if any(r[i]*s[j]!=r[j]*s[i]for i,j in [(0,1),(0,2),(1,2)])else 5
def stencils():
    probes=[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]
    examples=read(folder(87)/'examples/stencils.json')
    scenarios=[(v['title'],v['centers'],v['step'])for v in examples]
    scenarios += [('One moved',[(0,0)]*5+[(1,0)],1),('Two moved',[(0,0)]*4+[(2,0),(-1,0)],1),
                  ('Edges',[(-32,-32),(32,32),(32,-32),(-32,32),(0,0),(31,31)],32)]
    jobs=[];stats=[]
    for name,centers,h in scenarios:
        boxes=[[(x+u*h,y+v*h)for u,v in probes]for x,y in centers]
        blob=bytes(rank(tuple(sorted(set(t))))for t in product(*boxes))
        need(len(blob)==46656,'selection set')
        cmd=' '.join(map(str,[h,*(k for p in centers for k in p)])).encode()
        jobs.append((cmd,(0,blob,b'')))
        sizes=[blob.count(i)for i in range(7)]
        need(sum(sizes)==46656 and sizes[-1]>=720,'rank histogram')
        stats.append(dict(title=name,step=h,centers=centers,counts=sizes))
    for s in ['','?','0 '*13,'32 '*12,'-1 '*13,'33 '*13,'0'*513]:jobs.append((s.encode(),None))
    return jobs,dict(sets=stats,tuples=46656*len(stats))

def build(b,d,opt):
    src=reader(b)
    if b==86:
        subprocess.run(['cargo','build','--quiet','--offline','--locked','--target-dir',d]+(['--release']if opt else[]),
            cwd=src.parent,env=dict(os.environ,CARGO_BUILD_JOBS='2',RUSTFLAGS='-Dwarnings -C overflow-checks=yes'),check=True,timeout=210)
        return Path(d)/('release'if opt else'debug')/('design-reader'+('.exe'if os.name=='nt'else''))
    exe=Path(d)/('reader'+str(opt)+('.exe'if os.name=='nt'else''))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={opt}',src,'-o',exe],check=True,timeout=190)
    return exe
def key(record):
    if record is None:return [2,'reject']
    code,result,err=record
    return [code,len(result),digest(result),err.decode().strip()]
def main(b):
    jobs,stats=prices(b)if b<86 else schedules()if b==86 else stencils()
    canonical=[[digest(q),key(exp)]for q,exp in jobs]
    k=next(j for j,(_,v)in enumerate(jobs)if v and v[0]==0)
    control=key(jobs[k][1])
    raw=None
    with TemporaryDirectory()as td:
        for level in (0,3):
            exe=build(b,td,level)
            for rev in (False,True):
                seen=[None]*len(jobs)
                for j in (reversed(range(len(jobs)))if rev else range(len(jobs))):
                    request,y=jobs[j]
                    r=subprocess.run([exe],capture_output=True,input=request,timeout=140)
                    current=(r.returncode,r.stdout,r.stderr)
                    need(current==y if y is not None else r.returncode==2 and not r.stdout,(b,j,request[:60],key(current),key(y)))
                    seen[j]=key(current)
                hx=digest(pack(seen).encode())
                if raw is None:raw=hx
                need(hx==raw,'wire drift')
                trial=bytearray(jobs[k][1][1]);trial[len(trial)//2]^=1
                seen[k]=key((0,bytes(trial),b''))
                need([j for j,(_,v)in enumerate(jobs)if v and seen[j]!=key(v)]==[k],'missed byte change')
    return dict(b=b,folder=stems[b],levels=[0,3],orders=['forward','reverse'],source={f.relative_to(kit).as_posix():sha(f)for f in inputs(b)},
      control=dict(index=k+1,answer=control[2],byte=control[1]//2),requests=len(jobs),rejected=sum(v is None or v[0]==2 for _,v in jobs),
      digest=digest(pack(canonical).encode()),wirehash=raw,details=stats)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('b',type=int,choices=list(stems));p.add_argument('--check',action='store_true')
    a=p.parse_args()
    blob=(pack(main(a.b))+'\n').encode()
    if a.check:need(blob==(here/'results'/f'rows{a.b}.json').read_bytes(),'saved report differs')
    sys.stdout.buffer.write(blob)
