"""Generate all producible packets first, then fill the impossible rows. Compare full tables."""
from compare import job,table,reject,key,need,pack,sha,here,kit,digest
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
import json,sys,os,subprocess
def inputs():
    return [here/n for n in ['shared.py','arc.py','compare.py','copies.py','copies.rs']]
def wiring(k):return {1:['a'],2:['aa','ab'],3:['aaa','aab','aba','abb','abc']}[k]
def groups(s):
    slots=[(int(i>=len(s)//2),v)for i,v in enumerate(s)]
    return [tuple(j for j,c in enumerate(slots)if c==name)for name in sorted(set(slots))]
def outcomes(s):
    wires=groups(s);results={}
    weight=[sum(3**j for j in u)for u in wires]
    for values in product(range(3),repeat=len(wires)):
        key=sum(x*m for x,m in zip(values,weight,strict=True))
        need(key not in results,'duplicate packet')
        results[key]=tuple(len(wires)-values.count(t)for t in [0,1])
    return results
def cases():
    jobs=[];reports=[];rows=0
    for k in (1,2,3):
        for a,b in product(wiring(k),repeat=2):
            s=a+b;v=outcomes(s);n=3**len(s)
            rows+=n
            jobs.append(job(s,table((i,*v.get(i,('-','-')))for i in range(n))))
            shared=[j for j,cost in v.items()if max(cost)<=1]
            need(len(shared)==(2 if len(groups(s))==2 else 0),s)
            reports.append(dict(wiring=s,origins=len(groups(s)),consistent=len(v),possible=n,shared=sorted(shared)))
    return jobs+reject('aaaaaaa','a','ab','baaa','aaca','acaabc','ababc','ababa!','aa aa','aaaabz'),dict(
          rows=rows,patterns=reports)
def compare():
    jobs,stats=cases()
    canonical=[[digest(q),key(exp)]for q,exp in jobs]
    k=next(i for i,z in enumerate(jobs)if z[0]==b'abab')
    control=key(jobs[k][1]);raw=None
    with TemporaryDirectory()as td:
        for level in (0,3):
            exe=Path(td)/('copies'+str(level)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={level}',
                here/'copies.rs','-o',exe],check=True,timeout=75)
            for rev in [False,True]:
                rows=[None]*len(jobs)
                for i in sorted(range(len(jobs)),reverse=rev):
                    q,y=jobs[i]
                    r=subprocess.run([exe],input=q,capture_output=True,timeout=15)
                    current=r.returncode,r.stdout,r.stderr
                    need(current==y if y is not None else r.returncode==2 and not r.stdout,(q[:20],key(current)))
                    rows[i]=key(current)
                hx=digest(pack(rows).encode())
                if raw is None:raw=hx
                need(hx==raw,'drift')
                bad=bytearray(jobs[k][1][1]);bad[len(bad)//2]^=1
                rows[k]=key((0,bytes(bad),b''))
                need([i for i,(_,v) in enumerate(jobs)if v and rows[i]!=key(v)]==[k],'byte control')
    return dict(b=93,folder='one-faded',levels=[0,3],orders=['forward','reverse'],
         source={f.relative_to(kit).as_posix():sha(f)for f in inputs()},
         control=dict(index=k+1,answer=control[2],byte=control[1]//2),requests=len(jobs),rejected=sum(y is None for q,y in jobs),
         digest=digest(pack(canonical).encode()),wirehash=raw,details=stats)
if __name__=='__main__':
    blob=(pack(compare())+'\n').encode()
    if '--check'in sys.argv:need(blob==(here/'results/copies.json').read_bytes(),'response drift')
    sys.stdout.buffer.write(blob)
