"""Compare published Rust interfaces with alternative exact calculations."""
from clocks import *
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,os,subprocess,json,sys,copy
from functools import lru_cache
if not __debug__:raise SystemExit('Keep checks enabled.')
def pack(x):return json.dumps(x,separators=(',',':'),sort_keys=True,ensure_ascii=True)
def digest(x):return hashlib.sha256(x).hexdigest()
def row(x):return (pack(x)+'\n').encode()
def label(b):return 'kept'if b==0 else f'rows{b}'
def reader(b):return (kit/folders[b]if b else here)/'reader'
def fixture(b):return next((kit/folders[b]/'examples').glob('*.json'))
def files(b):
    base=[here/'compare.py',here/'clocks.py',*sorted(f for f in reader(b).iterdir()if f.suffix in ['.rs','.toml','.lock'])]
    if b:return base+[fixture(b)]
    return base+list(sorted(here.glob('Run*.terms')))+[here/(t+'.terms')for t in ('Tilt','Limit','Agreement','Axes','Decisions','Windows')]
def read_json(path):return json.loads(path.read_bytes())
def grade(co):
    a,b,c,m,n,k=co
    disc=b*b-4*a*c
    det=4*a*c*k+b*m*n-a*n*n-c*m*m-b*b*k
    return 'D' if not det else 'H' if disc>0 else 'E' if disc<0 else 'P'
def evaluate(co,x,y):
    a,b,c,m,n,k=co
    return x*(a*x+b*y+m)+y*(c*y+n)+k
def solve(data):
    # Integer elimination on the original five homogeneous evaluation rows.
    # Keep reduced integer row content. A missing pivot leaves a free column.
    a=[[x*x,x*y,y*y,x,y,1]for x,y in data]
    piv=[]
    for j in range(6):
        k=len(piv)
        t=next((i for i in range(k,5)if a[i][j]!=0),None)
        if t is None:continue
        a[k],a[t]=a[t],a[k]
        for i in range(k+1,5):
            if not a[i][j]:continue
            m,n=a[k][j],a[i][j]
            r=[x*m-y*n for x,y in zip(a[i],a[k])]
            g=gcd(*r)
            if g>1:r=[t//g for t in r]
            a[i]=r
        piv.append(j)
    if len(piv)<5:return None
    v=[int(i not in piv)for i in range(6)]
    for i,j in reversed(list(enumerate(piv))):
        h=-sum(x*y for x,y in zip(a[i],v));n=a[i][j]
        g=gcd(h,n);v=[z*(n//g)for z in v];v[j]=h//g
    return v
@lru_cache(maxsize=6000)
def kind(xs):
    z=solve(xs)
    return grade(z)if z else 'D'
def corners(points):
    return ''.join(kind(tuple((2*x+2*(mask>>(2*i)&1)-1,2*y+2*(mask>>(2*i+1)&1)-1)for i,(x,y)in enumerate(points)))for mask in range(1024))
def encode(data):
    return ''.join(f'{x},{y}\n'for x,y in data)
def name(c):return ['H','E','P','D'].index(c)
def quantities(t):return [t.count(k)for k in 'HEPD']
def panel(b):
    source=read_json(fixture(b))
    original={76:[12],77:[11],78:[10],82:[7,8,9]}[b]
    variants=[(j,c,readings(clocks[j],c))for j in original for c in range(15)]
    if b==77:
        need([t*10**10 for t in source['plan']]==clocks[11],'schedule')
        need(readings(clocks[11],11)==as_sites(source['centers']),'centers')
        for s in [-10**10,-1,1,10**10]:
            q=clocks[11][:];q[2]+=s;variants.append(('shift '+str(s),11,readings(q,11)))
    if b==78:
        need([t*10**9 for t in source['plan']]==clocks[10],'schedule')
        for j in range(5):
            for delta in [-10**9,10**9]:
                q=clocks[10][:];q[j]+=delta;variants.append(('shift '+str(j)+' '+str(delta),10,readings(q,10)))
    details=[];items=[]
    for j,c,pts in variants:
        t=corners(pts)
        if b==76:need(as_sites(source['rows'][c]['points'])==pts,'B76')
        if b==78 and type(j)is int:need(as_sites(source['reports'][str(c)]['centers'])==pts,'B78')
        if b==82:
            a=source[j-7];need(clocks[j]==a['times']and as_sites(a['rows'][c]['points'])==pts,'B82')
        degrees=quantities(t)
        need(sum(degrees)==1024,'corner count')
        item=[j,c,kind(tuple(pts)),*degrees]
        details.append(item)
        # Reverse the sites and ask for the new label order. This requires a bit permutation.
        for order in [[0,1,2,3,4],[4,3,2,1,0]]:
            def perm(m):return sum((m>>(2*i)&3)<<(2*v) for i,v in enumerate(order))
            trial=[pts[i]for i in order]
            labels=''.join(t[perm(k)]for k in range(1024))
            head=' '.join(map(str,[name(item[2]),*degrees]))
            items.append((encode(trial),head+'\n'+labels+'\n'))
    # Four five-point controls in the native frame, including a repeated observation.
    for pts,expected in [([(s,s*s)for s in range(-2,3)],'P'), ([(3,4),(5,0),(0,5),(-5,0),(0,-5)],'E'),
                        ([(z,120//z)for z in [1,2,3,4,5]],'H'),([(0,0),(0,0),(0,1),(1,0),(1,1)],'D'),
                        ([(10**18-x,-10**18+x*x)for x in range(5)],'P')]:
        t=corners(pts);need(kind(tuple(pts))==expected,'control')
        head=' '.join(map(str,[name(expected),*quantities(t)]))
        items.append((encode(pts),head+'\n'+t+'\n'))
    wrong=['','5,2\n'*4,'0,0\n'*6,'3,6,9\n'*5,'9,1\n'*4+'1000000000000000001,0','1,\n'*5,'xx,0\n'*5,'0'*513]
    items.extend((s,None)for s in wrong)
    info=dict(panels=details,cornerLabels=(len(items)-len(wrong))*1024)
    if b==76:
        a=readings(clocks[12],11)
        t=[[10*v for v in p]for p in a]
        rival=[]
        for k in [-3,-4]:
            q=copy.deepcopy(t);q[2][1]+=k
            eq=solve(q);need(eq and all(not evaluate(eq,*p)for p in q),'witness')
            need(all(abs(x-10*y)<5 for x,y in zip(flat(q),flat(a))),'same report')
            rival.append([q,grade(eq)])
        need([x[1]for x in rival]==['H','E'],'wrong twins')
        info['twins']=rival
    return items,info
def as_sites(data):return [tuple(map(int,q))for q in data]
def vertex(box,c):
    # Exact extrema of a quadratic on an axis-parallel rectangle.
    (l,h),(j,k)=box
    a,b,g,d,e,_=c
    use=[(x,y)for x in [l,h]for y in [j,k]]
    if g:use.extend((x,-(b*x+e)/(2*g))for x in [l,h])
    if a:use.extend((-(b*y+d)/(2*a),y)for y in [j,k])
    den=4*a*g-b*b
    if den:use.append((Q(b*e-2*g*d,den),Q(b*d-2*a*e,den)))
    v=[evaluate(c,x,y)for x,y in use if l<=x<=h and j<=y<=k]
    return min(v),max(v)
def table(b):
    data=read_json(fixture(b))
    c=list(map(int,data['hyperbola']));e=list(map(int,data['ellipse'if b==79 else'new']))
    need(grade(c)=='H'and grade(e)=='E','types')
    old=e if b==79 else list(map(int,data['old']))
    need(grade(old)=='E','old type')
    pts=[];out=[];miss=[];changed=[];clock=[]
    for q in data['rows']:
        if b==79:i,p,s,w=q['t'],q['blue'],q['gold'],[]
        else:i,p,s,w=q['tick'],q['arc'],q['new'],q['old']
        clock.append(i)
        p,s,w=[list(map(int,a))for a in (p,s,w)]
        pts.append([i,p,s,w])
        def affine(u,model):
            x,y,z=u;need(z>0,'denominator')
            v=Q(x,z),Q(y,z);need(not evaluate(model,*v),'incidence')
            return v
        h=affine(p,c);t=affine(s,e)
        need(h==location(i,48),'plan')
        G=10**11
        box=[(Q(2*closest(r*G)-1,2*G),Q(2*closest(r*G)+1,2*G))for r in h]
        for model,u in [(e,t),(old,affine(w,old)if w else None)]:
            lo,hi=vertex(box,model)
            if model==old and b==80 and not w:
                need(hi<0 or lo>0,'not excluded');miss.append(i)
            elif u:
                need(lo<=0<=hi and all(l<=x<=z for (l,z),x in zip(box,u)),'square')
        if b==80:out.append('MEET'if w else'MISS')
        for j in range(13):
            s0=10**j
            marks=''.join('='if closest(x*s0)==closest(y*s0)else'!'for x,y in zip(h,t))
            if j<12:need(marks=='==','shared')
            if j==12 and marks!='==':changed.append(i)
            out.append(f'{i} {j} {marks}')
    need(clock==[k for k in range(49)if b==80 or not k%3 or not k%4],'grid')
    def ledger(v):
        return ''.join(' '.join(map(str,[i,*p,*s,*(w or (['-']if b==80 else []))]))+'\n' for i,p,s,w in v)
    samples=[]
    for f in [1,3,13]:
        raw=ledger([[i,*[[k*(f if f==1 else f+2*j+(i%11))for k in u]for j,u in enumerate((p,s,w))]]for i,p,s,w in pts])
        samples.append((raw,'\n'.join(out)+'\n'))
    # All substituted alternatives still lie on the same ellipse.
    for i in range(len(pts)):
        v=copy.deepcopy(pts);v[i][2]=pts[(i+1)%len(pts)][2]
        samples.append((ledger(v),None))
    if b==80:
        for i in range(49):
            v=copy.deepcopy(pts);v[i][3]=[] if v[i][3]else pts[0][3]
            samples.append((ledger(v),None))
    for k in [1,2]:
        for j in [0,1,2]:
            v=copy.deepcopy(pts);v[0][k][j]=(v[0][k][j]+1)if j!=2 else 0
            samples.append((ledger(v),None))
    for raw in [ledger(pts[:-1]),ledger(pts+[pts[0]]),ledger(pts[::-1]),'','?\n','9'*66000]:samples.append((raw,None))
    return samples,dict(ticks=clock,changes=changed,excluded=miss,relabeled=len(pts),comparisons=len(clock)*26)
def clock_read(b):
    data=read_json(fixture(b))
    T0=10**33
    def roll(t):
        return [closest(x*10**10)for x in location(t,T0)]
    centers=as_sites(data['centers'])
    times=[n*10**20 for n in clocks[10]]
    need(centers==list(map(lambda u:tuple(roll(u)),times)),'reading')
    tests={0,1,T0-1,T0};transitions=[]
    for i,t in enumerate(times):
        tests.add(t)
        for j in [0,1]:
            for dir in [-1,1]:
                best=0;stop=t if dir<0 else T0-t
                def hit(k):return roll(t+dir*k)[j]==centers[i][j]
                need(not hit(stop),'unbounded')
                while stop-best>1:
                    z=(stop+best)//2
                    if hit(z):best=z
                    else:stop=z
                need(hit(best)and not hit(stop),'bracket')
                transitions.append([stop,i,j,dir])
                for k in range(-4,5):tests.add(t+dir*(stop+k))
    transitions.sort()
    q,i,j,s=transitions[0];need([i,j,s]==[4,1,-1] and list(map(int,data['bracket'][:2]))==[q-1,q],'first slip')
    for t in times:
        tests.update([t-q,t-q+1,t+q-1,t+q])
    order=sorted(tests);items=[]
    for ls in [[x]for x in order]+[order,order[::-1],order[:5]*4]:
        items.append((''.join(str(t)+'\n'for t in ls),''.join('%d %d\n'%tuple(roll(t))for t in ls)))
    items.extend((s,None)for s in ['','\n','0\n\n',' ','1.1','+1','-1','0'*35,str(T0+1),'123\n7a'])
    return items,dict(transitions=transitions,inputs=len(order),before=roll(times[-1]-q+1),after=roll(times[-1]-q))
def exposed(f,u):
    n=0
    for i,v in enumerate(u):
        if v==2*f[i]:n|=1<<i
    return n
def records():
    return [(a,b)for a in range(7,11)for b in range(a+1,12)]
def condition(a,b):
    f,ties=pieces(a,b)
    active=sum(1<<j for j,s in ties)
    need(all(sign(i)==s for i,s in ties),'backward contact')
    old=flat(readings(clocks[a],a))
    text=' '.join(map(str,[10**(b-a),*(x for uv in zip(old,f)for x in uv)]))+'\n'
    return f,active,text
def point(f,m):
    t=[2*v+sign(i)*(1-(m>>i&1))for i,v in enumerate(f)]
    need(exposed(f,t)==m,'retention code')
    return pairs(t)
def assess(f,m):
    site=point(f,m)
    a,d,u=diag([(x,x+20*y)for x,y in site])
    need(u!=0 and (d<0 or (a<0 and d>0)),'unresolved')
    need(grade(solve(site))==('H'if d>0 else'E'),'original axes')
    return a,d
def trim():
    jobs=[];summaries=[];count=0
    for a,b in records():
        f,active,text=condition(a,b)
        masks=[m for m in range(1024)if (m&~active)==0]
        count+=len(masks);win=[];fragile=[];out=[str(active)]
        for m in masks:
            h,d=assess(f,m)
            if h<0:
                win.append(m)
                if diag(point(f,m))[0]>=0:fragile.append(m)
            out.append(f'{m} {h} {d}')
        need(all(m|1<<i in win for m in win for i in range(10)if active>>i&1),'monotonicity')
        price=min(m.bit_count()for m in win)
        cheap=[m for m in win if m.bit_count()==price]
        minimal=[m for m in win if all(m&~(1<<i) not in win for i in range(10)if m>>i&1)]
        need(all(any(x&m==x for x in minimal)==(m in win) for m in masks),'antichain')
        byCost=[sum(x.bit_count()==i for x in win)for i in range(active.bit_count()+1)]
        summaries.append(dict(before=a,after=b,active=active,subsets=len(masks),price=price,
                        cheapest=cheap,minimal=minimal,won=len(win),byCost=byCost,tilt=fragile))
        jobs.append((text,'\n'.join(out)+'\n'))
    words=jobs[-1][0].split()
    for s in ['','zz','1 5','2 '+'0 '*20,'1'*1025,'\n'+jobs[1][0],' '.join(words[:-1]),' '.join(words+['1']),
              ' '.join(words[:2]+['0']+words[3:]),' '.join(words[:3]+[str(int(words[3])-1)]+words[4:])]:
        jobs.append((s,None))
    return jobs,dict(transitions=summaries,subsets=count)
def dataset(b):
    if b==0:return trim()
    if b==81:return clock_read(b)
    if b in (79,80):return table(b)
    return panel(b)
def build(b,td,level):
    env=dict(os.environ,CARGO_BUILD_JOBS='2',RUSTFLAGS='-Dwarnings -C overflow-checks=yes')
    subprocess.run(['cargo','build','--locked','--offline','--quiet','--target-dir',td]+(['--release']if level==3 else[]),
        env=env,cwd=reader(b),timeout=240,check=True)
    name=('fine-reader'if b==0 else'timing-reader'if b==81 else'dial-reader'if b in (79,80)else'five-boxes')
    return Path(td)/('debug'if level==0 else'release')/(name+('.exe'if os.name=='nt'else''))
def compare(b):
    samples,details=dataset(b)
    h=hashlib.sha256()
    for q,s in samples:h.update(row([q,s]))
    raw=None
    with TemporaryDirectory()as d:
        for level in [0,3]:
            exe=build(b,d,level)
            for reverse in [False,True]:
                log=[None]*len(samples)
                for i in (reversed(range(len(samples)))if reverse else range(len(samples))):
                    q,s=samples[i]
                    p=subprocess.run([exe],input=q.encode(),capture_output=True,timeout=40)
                    ans=p.stdout.decode('ascii')
                    need((p.returncode==2 and not ans) if s is None else
                         (p.returncode==0 and ans==s and not p.stderr),
                        (b,i,q[:106],s and s[:140],p.returncode,ans[:140],p.stderr[:140]))
                    log[i]=[p.returncode,ans,p.stderr.decode('ascii')]
                check=digest(pack(log).encode())
                if raw is None:raw=check
                need(check==raw,'build/order changed')
                k=next(i for i,(_,t)in enumerate(samples)if t is not None and len(t)>=4)
                def mismatches():
                    return [j for j,(_,s)in enumerate(samples)if (None if log[j][0]else log[j][1])!=s]
                need(not mismatches(),'reply sequence')
                r=log[k][1];log[k][1]=('0'if r[0]!='0'else'1')+r[1:]
                need(mismatches()==[k],'undetected reply')
    return dict(b=b or 78,folder=folders[b or 78],requests=len(samples),invalid=sum(y is None for x,y in samples),
        digest=h.hexdigest(),wirehash=raw,levels=[0,3],orders=['forward','reverse'],
        source={p.relative_to(kit).as_posix():sha(p)for p in files(b)},details=details,
        control=dict(index=k+1,answer=r.splitlines()[0][:92],change='first character of reply'))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('basket',type=int,choices=[0,*folders]);p.add_argument('--check',action='store_true')
    b=p.parse_args()
    obj=compare(b.basket)
    data=row(obj)
    if b.check:need(data==(here/'results'/(label(b.basket)+'.json')).read_bytes(),'record changed')
    sys.stdout.buffer.write(data)
