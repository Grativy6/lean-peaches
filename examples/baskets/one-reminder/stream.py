"""Executable comparison. Reports contain normalized response identities, not binaries."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,os,subprocess,hashlib,json
here=Path(__file__).resolve().parent
kit=here.parent
original=here/'original'
def need(c,t):
    if not c:raise ValueError(t)
def read(path):return json.loads(path.read_bytes())
def pack(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True)
def digest(blob):return hashlib.sha256(blob).hexdigest()
def sha(path):return digest(path.read_bytes())
def pins(fs):
    return {p.relative_to(kit).as_posix():sha(p)for p in fs}
def check(key,src,fs,jobs,details,control):
    need(len(set(x for x,_ in jobs))==len(jobs),'duplicate request')
    def summary(q,v):
        return [digest(q),0,len(v),digest(v)]if v is not None else [digest(q),2,0,digest(b'')]
    saved=[summary(q,v)for q,v in jobs]
    with TemporaryDirectory() as temp:
        for level in (0,3):
            exe=Path(temp)/('viewer'+str(level)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={level}',here/src,'-o',exe],
                 check=True,timeout=150)
            for rev in (False,True):
                observed=[None]*len(jobs)
                for j in sorted(range(len(jobs)),reverse=rev):
                    q,y=jobs[j]
                    p=subprocess.run([exe],input=q,capture_output=True,timeout=45)
                    need((p.returncode==2 and not p.stdout)if y is None else
                       (p.returncode==0 and not p.stderr and p.stdout==y),(j,q[:60],p.returncode,p.stderr[:90],summary(q,p.stdout),saved[j]))
                    observed[j]=summary(q,None if p.returncode==2 else p.stdout)
                need(observed==saved,'drift')
                i,x,y=control
                q,base=jobs[i]
                v=bytearray(base)
                need(v[x]!=v[y],'control must move two different answers')
                v[x],v[y]=v[y],v[x]
                need(v.count(v[x])==base.count(v[x])and v.count(v[y])==base.count(v[y]),'control summaries')
                observed[i]=summary(q,v)
                need([j for j,z in enumerate(observed)if z!=saved[j]]==[i]and
                    [j for j,z in enumerate(v)if z!=base[j]]==sorted([x,y]),'missed trade')
    return dict(study=key,control=dict(request=i,positions=[x,y],before=[base[x],base[y]]),
        requests=len(jobs),rejected=sum(v is None for q,v in jobs),answers=sum(len(v)for q,v in jobs if v),
        levels=[0,3],orders=['forward','reverse'],digest=digest(pack(saved).encode()),replies=saved,details=details,
        source=pins([*fs,here/src,here/'stream.py']))
def issue(result,filename):
    blob=(pack(result)+'\n').encode()
    if '--check'in sys.argv:need(blob==(here/'results'/filename).read_bytes(),filename)
    sys.stdout.buffer.write(blob)
def req(*t):return ' '.join(map(str,t)).encode()
def invalid(*seq):return [(q.encode(),None)for q in ['','-1','?','0'*620,*seq]]
