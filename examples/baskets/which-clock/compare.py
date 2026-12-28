"""Check each study's original Rust outputs against a second route on explicit finite requests."""
from arc import *
from itertools import combinations
from tempfile import TemporaryDirectory
from math import comb
import argparse,ast,os,subprocess,sys
stems=folders
def digest(x):return hashlib.sha256(x).hexdigest()
def folder(b):return kit/stems[b]
def reader(b):return next((folder(b)/'reader').glob('*.rs'))
def inputs(b):
    fs=[here/n for n in ('shared.py','arc.py','compare.py')]+[reader(b)]
    if b==92:fs.append(folder(92)/'data.py')
    if b in (94,95):fs.append(folder(b)/'examples/evidence.json')
    return fs
def line(s):return (str(s)+'\n').encode()
def table(rows):return b''.join(line(' '.join(map(str,row)))for row in rows)
def job(s,buf):return (s if isinstance(s,bytes)else str(s).encode(),(0,buf,b''))
def reject(*args):return [(s.encode(),None)for s in ('','?','-1','1'*1002,*args)]
def rounded(p,offset,m,x):
    v=at(REF[2],x)
    return offset*m+(2*m*at(p,x)+v)//(2*v)
def events(n):
    m=10**n
    edges=[]
    for c,p,off in [('x',REF[0],844),('y',REF[1],-87)]:
        for j in range(rounded(p,off,m,0),rounded(p,off,m,1)):
            wall0=tuple(2*m*a-(2*(j-off*m)+1)*b for a,b in zip(p,REF[2],strict=True))
            edges.append((bracket(wall0,10**9),c,j))
    return sorted(edges)
def time_order():
    rows=events(1)
    order=[(0 if a=='x' else 11)+j-(8440 if a=='x'else -866)for t,a,j in rows]
    need(sorted(order)==list(range(15)),'label order')
    return rows,order
def positions():
    ts=[];jobs=[]
    for n in range(4):
        e=events(n);jobs.append(job(n,table(e)))
        ts.append([sum(1 for _,a,_ in e if a==c)for c in 'xy'])
    return jobs+reject('4','1 2'),dict(xy=ts,rows=sum(map(sum,ts)))
def eights():
    divs=['x'*x+'y'*(l-x)for l in range(1,17)for x in range(l+1)]
    stream=''.join(c for _,c,_ in time_order()[0])
    divs+= [stream,stream[::-1],'xy'*8,'yx'*8]
    jobs=[];rows=0;time=None
    answers={(x,y):sum(comb(x,k)*comb(y,8-k)for k in (3,4,5))for x in range(17)for y in range(17-x)}
    formats={a:line(v)for a,v in answers.items()}
    for s in divs:
        mask=int(''.join('1'if a=='x'else'0'for a in s[::-1]),2)
        def index(i):return (i&mask).bit_count(),(i&~mask).bit_count()
        n=2**len(s)
        jobs.append(job(s,b''.join(formats[index(i)]for i in range(n))))
        if s==stream:time=answers[index(n-1)]
        rows+=n
    return jobs+reject('xy\n','x'*17,'z'),dict(rows=rows,stream=stream,cores=time,requests=len(divs))
def clocks():
    rows,indices=time_order()
    need(shape(OVAL)=='ellipse','rival type')
    dif=[];jobs=[]
    for n in range(10):
        a,b=ticks(REF,n),ticks(OVAL,n)
        dif.append([NAMES[i]for i in indices if a[i]!=b[i]])
        jobs.append(job(n,table([(c,j,a[i],b[i])for (_,c,j),i in zip(rows,indices,strict=True)])))
    need([not v for v in dif]==[True]*8+[False]*2,'first split')
    return jobs+reject('10','1 2'),dict(rows=len(rows)*10,divergence=dif)
@lru_cache(None)
def slope(n,d,i,j):
    a,b,c=REF[d];u,v,w=REF[2]
    # Rational difference quotient with the common factor (j-i) removed symbolically.
    return F(n*n*((b*u-a*v)*n*n+(c*u-a*w)*(i+j)*n+(c*v-b*w)*i*j),at(REF[2],i,n)*at(REF[2],j,n))
def gaps(tilt=False):
    jobs=[];rows=0;ranges={}
    for n in range(3 if tilt else 2,17):
        data=[]
        for d in range(1 if tilt else 2):
            for i,j,k in combinations(range(n+1),3):
                u,v=slope(n,d,i,j),slope(n,d,j,k)
                a,b=int(u*10**6),int(v*10**6)
                exact=(v-u)*n/(k-i)
                if tilt:
                    s=2500000000*n
                    lo=s*(b-a-1)//((k-i)*(b+1));hi=1+s*(b-a+1)//((k-i)*b)
                    target=2500000000*exact/v
                    need(2870000<lo<target<hi<3300000,'inclination')
                    data.append((i,j,k,lo,hi))
                else:
                    L,H=[(1000,10000),(-10000,100)][d];target=10**6*exact
                    need(L<target<H,'curvature')
                    data.append((d,i,j,k,a,b))
                p,q=ranges.get(str(d),(target,target))
                ranges[str(d)]=min(p,target),max(q,target)
        rows+=len(data);jobs.append(job(n,table(data)))
    return jobs+reject('2'if tilt else '1','17','3 4'),dict(rows=rows,ranges={k:list(map(str,v))for k,v in ranges.items()})
def screens():
    # Read coefficient literals without running the producer.
    vals=next(ast.literal_eval(a.value)for a in ast.parse((folder(92)/'data.py').read_bytes()).body
              if isinstance(a,ast.Assign)and getattr(a.targets[0],'id','')=='RIVALS')
    jobs=[];loss=[];counts=[]
    for n in range(12):
        a=ticks(REF,n)
        if n<8:need(ticks(OVAL,n)==a,'coarse')
        else:
            for i,p in enumerate(vals[2:]):
                t=tuple(map(tuple,[vals[0],p,vals[1]]))
                need(shape(t)=='ellipse','alternate')
                missed=[j for j,(r,s)in enumerate(zip(a,ticks(t,n),strict=True))if r!=s]
                need(missed==[11+i],(n,i,missed))
                loss.append([n,NAMES[11+i]])
        def tag(m):
            if n<8:return 'coarse'
            if (m&2047).bit_count()<3:return 'line'
            return next((NAMES[i] for i in range(11,15)if not (m>>i&1)),'forced')
        t=[tag(m)for m in range(32768)]
        counts.append({k:t.count(k)for k in sorted(set(t))})
        jobs.append(job(n,('\n'.join(t)+'\n').encode()))
    return jobs+reject('12','1 2'),dict(rows=12*32768,fates=counts,rivals=loss)
def evidence(b):
    p=read(folder(b)/'examples/evidence.json')
    a=ticks(REF,12)
    need(p['timePlaces']==12 and list(a)==p['xtimes']+p['ytimes'],'clock face')
    w=p['winners'];e=[];u=[]
    for row in p['rivals']:
        t=tuple(tuple(map(int,v))for v in row['coefficients'])
        hits=[r==s for r,s in zip(a,ticks(t,12),strict=True)]
        m=sum(1<<i for i in range(11)if hits[i])
        need(shape(t)=='ellipse'and hits[11:]==[True]*3+[False]and m==row['mask'],'rival')
        e.append(m);u.append(row['private'])
    return w,e,u
def trade(x,i,j):
    d=(1<<i)|(1<<j)
    return x^d if (x&d).bit_count()==1 else x
def words(vec):return ' '.join(map(str,vec))
def fives():return [v for v in range(2048)if v.bit_count()==5]
def upward(w):
    good=bytearray(2048)
    for m in w:good[m]=1
    for s in range(2048):
        if not good[s]:continue
        for i in range(11):good[s|1<<i]=1
    return good
def designs():
    w,e,u=evidence(94)
    good=upward(w)
    def table0(w,e):
        values=[0]*2048
        for j,m in reversed(list(enumerate(e,1))):
            p=m
            while True:
                values[p]=-j
                if p==0:break
                p=(p-1)&m
        for j,m in reversed(list(enumerate(w,1))):
            p=2047^m;v=p
            while True:
                need(values[v|m]>=0,'collision');values[v|m]=j
                if v==0:break
                v=(v-1)&p
        need(all(values),'gap')
        return table(enumerate(values))
    jobs=[job(words(w+e+u),table0(w,e)),job(words((u+e+w)[::-1]),table0(w[::-1],e[::-1]))]
    shifted=[]
    for i,j in combinations(range(11),2):
        f=lambda v:trade(v,i,j)
        data=list(map(f,w+e+u))
        jobs.append(job(words(data),table0(data[:52],data[52:83])))
        diff=[m for m in fives()if good[m]!=good[f(m)]]
        shifted.append(dict(exchange=[i+1,j+1],different=len(diff),all=sum(good[m]!=good[f(m)]for m in range(2048)),ellipses=sum(m!=f(m)for m in e)))
    return jobs+reject(words(w+e+u[:-1]),words(w+e+[u[1]]+u[1:]),words([0]+w[1:]+e+u)),dict(
        rows=len(jobs)*2048,rivals=len(e),all=sum(good),five=sum(good[m]for m in fives()),swaps=shifted)
def triangles(w):
    # Build a graph using only winning cores. A clique still has to win as a union.
    good=upward(w)
    nodes=[s for s in fives()if not good[s]]
    later={s:{u for u in nodes if s<u and not good[s|u]}for s in nodes}
    return [(s,t,u)for s in nodes for t in sorted(later[s])for u in sorted(later[s]&later[t])if good[s|t|u]]
def teams():
    w,e,u=evidence(95)
    triples=triangles(w)
    raw=table(triples);jobs=[job(words(e),raw),job(words(e[::-1]),raw)]
    alt=triangles([trade(m,1,10)for m in w])
    jobs.append(job(words([trade(m,1,10)for m in e]),table(alt)))
    S,T=set(triples),set(alt)
    need(len(S)==len(T)==109355 and S!=T,'team control')
    return jobs+reject(words(e[:-1]),words(e[:-1]+[e[0]]),words(e[:-1]+[2047])),dict(
        rows=len(triples)*3,triples=len(S),exchange=[2,11],both=len(S&T),only=len(S-T),old=min(S-T),new=min(T-S))
def build(b,d,opt):
    src=reader(b)
    exe=Path(d)/('reader'+str(opt)+('.exe'if os.name=='nt'else''))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={opt}',src,'-o',exe],check=True,timeout=190)
    return exe
def key(record):
    if record is None:return [2,'reject']
    code,result,err=record
    return [code,len(result),digest(result),err.decode().strip()]
def main(b):
    jobs,stats={88:positions,89:eights,90:clocks,91:gaps,92:screens,93:lambda:gaps(True),94:designs,95:teams}[b]()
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
