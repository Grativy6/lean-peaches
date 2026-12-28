"""Corrected reader. Expose one decision byte per design set. Python uses pair separations and intersection sizes."""
import hashlib,json,subprocess,os,sys,re
from itertools import combinations,permutations,product
from pathlib import Path
from functools import lru_cache
from collections import Counter
from tempfile import TemporaryDirectory
from math import comb
here=Path(__file__).resolve().parent
base=here.parent/'fifty-two'
def need(c,t):
    if not c:raise ValueError(t)
def read(f):return json.loads(f.read_bytes())
def pack(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def inputs():
    return [here/n for n in ('wirecheck.py','wires.rs')]+[base/'examples/evidence.json',base/'lean/Layouts.lean',base/'rocq/Layouts.v']
def inventory():
    w=read(base/'examples/evidence.json')['winners']
    need(len(w)==len(set(w))==52 and all(type(x)is int and x.bit_count()==5 and 0<x<2048 for x in w),'source')
    for f in inputs()[-2:]:
        s=f.read_text(encoding='utf8')
        body=re.search(r'(?s)\bwinners\s*:\s*(?:List Nat|list N)\s*:=\s*\[([^]]+)\]',s)
        need(w==list(map(int,re.findall(r'\d+',body[1]))),f)
    return w
def intersection(rows):
    value=2047
    for v in rows:value &= v
    return value
@lru_cache(None)
def candidates(pattern):
    # Equivalent rows must have the same multiset of pair intersection sizes.
    groups=[tuple(j for j,v in enumerate(pattern)if v==tag)for tag in sorted(set(pattern))]
    n=len(pattern);found=[]
    for pieces in product(*(permutations(g)for g in groups)):
        p=[0]*n
        for g,part in zip(groups,pieces):
            for i,w in zip(g,part):p[i]=w
        if p!=list(range(n)):found.append(tuple(p))
    return found
@lru_cache(None)
def needed(p):
    # Equality of every intersection count determines exact cell multiplicities by inclusion-exclusion.
    rows=[]
    for size in range(2,len(p)):
        for s in combinations(range(len(p)),size):
            t=tuple(sorted(p[i]for i in s))
            if s!=t:rows.append((s,t))
    return rows
@lru_cache(None)
def pairs(x,y):return (x&y).bit_count()
def n_sym(r):
    sig=tuple(sum(8**pairs(x,y)for y in r)for x in r)
    n=1
    for p in candidates(sig):
        if all(intersection(r[i] for i in s).bit_count()==intersection(r[i] for i in t).bit_count()for s,t in needed(p)):
            n+=1
    return n
def all_cases(w,n):
    pairs=list(combinations(range(11),2))
    sep={x:sum(1<<k for k,(i,j)in enumerate(pairs)if (x>>i^x>>j)&1)for x in w}
    out=bytearray();examples={}
    for r in combinations(w,n):
        check=mask=0
        for x in r:check|=sep[x];mask|=x
        ok=n_sym(r)if check==(1<<55)-1 else 0
        if ok==1 and mask==2047 and 'awake'not in examples:examples['awake']=r
        out.append(ok+128*(mask==2047))
    need(len(out)==comb(len(w),n),'coverage')
    return bytes(out),examples
def stats(blob):
    sizes=Counter(blob)
    return dict(rows=len(blob),indexed=sum(t for v,t in sizes.items()if v&127),unlabelled=sizes[1]+sizes[129],
        alwaysIndexed=sum(t for v,t in sizes.items()if v>128),alwaysUnlabelled=sizes[129],
        byCode={str(v):sizes[v]for v in sorted(sizes)},sha256=sha(blob))
def request(n,w):return (' '.join(map(str,[n,*w]))+'\n').encode()
def table(w):
    report={};jobs=[]
    for n in (4,5):
        blob,x=all_cases(w,n)
        report[str(n)]={**stats(blob),'examples':x}
        jobs.append((request(n,w),blob))
        # A smaller asymmetric slice, deliberately in the other order, and one true relabelling.
        for v in (w[3::3][::-1],sorted(w)[::3]):
            test,_=all_cases(v,n)
            jobs.append((request(n,v),test))
        flip=lambda m:m^1026 if (m&1026).bit_count()==1 else m
        jobs.append((request(n,list(map(flip,w))),blob))
    for n,v in [(3,w),(5,w[:4]),(4,[0]*4),(5,w[:5]*2),(4,w+[31]),(5,[2048,*w[:6]]),(5,['01547',*w[1:9]])]:
        jobs.append((request(n,v),None))
    jobs.extend([(s,None)for s in (b'',b'?',b'4 '*201)])
    return jobs,report
def survey():
    w=inventory();jobs,summary=table(w)
    need(summary['4']['indexed']==9009 and summary['4']['unlabelled']==0,'four')
    raw=[];control=None
    with TemporaryDirectory()as td:
        for opt in (0,3):
            exe=Path(td)/('roster'+str(opt)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-C','overflow-checks=yes','-Dwarnings','-C',f'opt-level={opt}',
                here/'wires.rs','-o',exe],check=True,timeout=120)
            for rev in [False,True]:
                seen=[None]*len(jobs)
                for i in sorted(range(len(jobs)),reverse=rev):
                    request_bytes,expected=jobs[i]
                    p=subprocess.run([exe],input=request_bytes,capture_output=True,timeout=190)
                    need((p.returncode==2 and p.stdout==b'')if expected is None else
                        (p.returncode==0 and p.stdout==expected and not p.stderr),('different',i,p.returncode,len(p.stdout),p.stderr[:120]))
                    seen[i]=[sha(request_bytes),p.returncode,sha(p.stdout)]
                    if i==4:
                        # Preserve all totals by trading two decisions in the stream.
                        q=bytearray(p.stdout);a=q.index(129);b=q.index(128)
                        q[a],q[b]=q[b],q[a]
                        need(Counter(q)==Counter(expected)and q!=expected,'missed trade')
                        changed=[j for j,(x,y)in enumerate(zip(q,expected,strict=True))if x!=y]
                        need(changed==sorted([a,b]),'trade positions')
                        control=[dict(index=j,original=expected[j],changed=q[j])for j in changed]
                raw.append(sha(pack(seen).encode()))
    need(len(set(raw))==1,'wire drift')
    return dict(b=94,folder='fifty-two',digest=raw[0],requests=len(jobs),rejected=sum(t is None for q,t in jobs),
        levels=[0,3],orders=['forward','reverse'],control=control,details=summary,
        source={f.relative_to(here.parent).as_posix():sha(f.read_bytes())for f in inputs()})
if __name__=='__main__':
    record=(pack(survey())+'\n').encode()
    if '--check'in sys.argv:need(record==(here/'results/survey.json').read_bytes(),'report drift')
    sys.stdout.buffer.write(record)
