"""Exhaustive projected traces, retaining axis events and their displayed precision."""
from grid import *
from contrast import RIVAL,x0,y0,window,raw,inside
def digest(x):return hashlib.sha256(x).hexdigest()
from pathlib import Path
import argparse,sys,os,subprocess
from tempfile import TemporaryDirectory
def inputs():
    return [here/x for x in ['grid.py','contrast.py','inventory.json','voices.py','voices.rs','mix/inventory.json']]
def word(c):
    # For each horizontal event, count the vertical crossings strictly before it.
    # The branch increasing in x has derivative +sqrt(discriminant).
    out=bytearray();prev=L
    a,b,m,d,e,f=c
    for y in range(B+1,T+1):
        u=b*y+d*G;v=(m*y+e*G)*y+f*G*G
        delta=u*u-4*a*v;z=isqrt(delta)
        if a<0 and z*z<delta:z+=1
        stop=(z-u)//(2*a)
        need(value(c,stop,y)<0<value(c,stop+1,y),'floor sign')
        stop=min(R,max(L,stop))
        need(prev<=stop,'event order')
        out+=bytes(stop-prev);out.append(1);prev=stop
    out+=bytes(R-prev)
    need(len(out)==R-L+T-B and out.count(1)==T-B,'labels')
    return bytes(out)
def tags(s,keys):
    i=j=0
    k,m=keys
    v=bytearray(len(s))
    for step,u in enumerate(s):
        if u:v[step]=m[j];j+=1
        else:v[step]=k[i];i+=1
    need((i,j)==(len(k),len(m)),'projection')
    return bytes(v)
def project(seq,a,b):
    gone=bytes(i for i in range(16)if not ((a if i<8 else b)>>(i%8)&1))
    return seq.translate(bytes(int(i>=8)for i in range(256)),gone)
def differences(u,v):
    i=0;out=[]
    while i<len(u):
        if u[i]==v[i]:i+=1;continue
        need(u[i:i+2]==v[i:i+2][::-1]and len(u[i:i+2])==2,'not an adjacent swap')
        x=L+u.count(0,0,i)+1;y=B+u.count(1,0,i)+1
        out.append([x,y,i+1,digits(x),digits(y),int(u[i])])
        i+=2
    return out
def observations(mode):
    keys=(bytes(digits(i)for i in range(L+1,R+1)),bytes(8+digits(j)for j in range(B+1,T+1)))
    true=word(H);base=tags(true,keys)
    items=[];rows=[]
    if mode=='mixed':names=[('arc',H),('mixed',RIVAL)]
    else:names=[('arc',H),('early',EARLY),('late',LATE)]
    for name,C in names:
        w=true if name=='arc'else word(C)
        swaps=differences(true,w)
        labels=base if name=='arc'else tags(w,keys)
        defects=[]
        for i in range(7):
            for j in range(7):
                if project(labels,1<<i,1<<j)!=project(base,1<<i,1<<j):defects.append([i,j])
        settings=[(255,255),(127,127),(128,128),(0,0),(0,127),(127,0),
                  (32,64),(64,32),(96,96)]+[(1<<i,1<<i)for i in range(7)]
        for a,b in settings:items.append((f'{name} {a} {b}',project(labels,a,b)))
        full=project(labels,127,127)
        rows.append(dict(name=name,swaps=swaps,coarse=digest(full),coarseCount=len(full),
                         raw=digest(w),defects=defects))
    if mode=='mixed':
        need(rows[1]['defects']==[[5,6]],'other precision pair')
        need([[i,j]for i,j,_,x,y,_ in rows[1]['swaps']if 7 not in (x,y)]==[[x0,y0]],'other display crossing')
        details=dict(rows=rows,ticks=[list(window(j))for j in (10,11,12)])
        items.extend((s,None)for s in ['arc 255','mixed 256 64','extra 0 0','0'*65,'mixed x y','mixed 2 3 4'])
        return items,details
    clashes=rows[1]['swaps'];pairs=read(here/'inventory.json')['conflicts']
    need([[x,y]for x,y,*_ in clashes]==pairs and not rows[2]['swaps'],'proof conflicts')
    need(rows[0]['coarseCount']==1729754 and len({r['coarse']for r in rows})==1,'visible order')
    visible=sum(1<<(2*j+k)for j,p in enumerate(pairs)for k,z in enumerate(p)if digits(z)<7)
    table=bytes(int(all((mask>>(2*j))&3!=3 for j in range(7))) for mask in range(1<<14))
    valid=[i for i,fits in enumerate(table)if fits]
    complete=[i for i in valid if i&visible==visible and i.bit_count()==7]
    same=[i for i in valid if i&visible==visible]
    need(len(valid)==2187 and len(complete)==4,'counts')
    items.append(('plans',table))
    items.extend((s,None)for s in ['','plans 7','arc -1 0','late 0 256','early 0','0'*65])
    details=dict(rows=rows,visible=visible,count=len(valid),preserving=len(same),optimal=complete,
                 ways=[sum(m.bit_count()==k for m in valid)for k in range(8)],planHash=digest(table))
    return items,details
def main(mode):
    items,details=observations(mode)
    def key(s):return None if s is None else [len(s),digest(s)]
    answer=[key(data)for _,data in items]
    hx=digest(pack([[q,k]for (q,_),k in zip(items,answer,strict=True)]).encode())
    with TemporaryDirectory()as tmp:
        for opt in [0,3]:
            program=Path(tmp)/('voices'+str(opt)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}','-C','overflow-checks=yes',here/'voices.rs','-o',program],check=True,timeout=140)
            for rev in (False,True):
                seen=[None]*len(items)
                for i in reversed(range(len(items)))if rev else range(len(items)):
                    cmd,want=items[i]
                    v=subprocess.run([program],input=cmd.encode(),capture_output=True,timeout=70)
                    need((v.returncode==2 and not v.stdout)if want is None else
                        v.returncode==0 and not v.stderr and v.stdout==want,(mode,opt,i,cmd,v.returncode))
                    seen[i]=None if v.returncode else key(v.stdout)
                need(seen==answer,'wrong sequence')
                k=next(j for j,(q,_)in enumerate(items)if q==('plans'if mode=='plans'else'mixed 32 64'))
                fake=bytearray(items[k][1]);fake[len(fake)//2]^=1;seen[k]=key(fake)
                need([i for i,(x,y) in enumerate(zip(answer,seen))if x!=y]==[k],'missed control')
    b=85 if mode=='plans'else 83
    return dict(b=b,folder=stems[b],requests=len(items),rejected=sum(v is None for _,v in items),
      orders=['forward','reverse'],levels=[0,3],digest=hx,details=details,
      source={p.relative_to(kit).as_posix():sha(p)for p in inputs()},
      control=dict(index=k+1,byte=len(fake)//2,answer=answer[k][1]))
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=['plans','mixed'])
    parser.add_argument('--check',action='store_true')
    a=parser.parse_args()
    body=(pack(main(a.mode))+'\n').encode()
    if a.check:need(body==(here/'results'/(a.mode+'.json')).read_bytes(),'stale result')
    sys.stdout.buffer.write(body)
