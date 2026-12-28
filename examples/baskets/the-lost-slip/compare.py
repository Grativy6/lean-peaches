"""The original Rust programs run in two builds. Compare one ordered answer per input."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,json,hashlib,subprocess
from lostmail import need
here=Path(__file__).resolve().parent
desk=here.parent
directories=dict(enumerate('without-drawers only-the-second price-the-bit all-callbacks two-at-the-till five-faces'.split(),57))
programs=dict(enumerate('clerk stock reader receipt till queries'.split(),57))
def sha(file):return hashlib.sha256(file.read_bytes()).hexdigest()
def pack(value):return json.dumps(value,separators=(',',':'),sort_keys=True,ensure_ascii=True)
def common(b):
    return [here/'compare.py',here/'lostmail.py',here/'letters.py',here/'invoice.py',
        desk/directories[b]/(programs[b]+'.rs')if b else here/'reconstruct.rs']
def visit(pairs):
    h=hashlib.sha256()
    for q,a in pairs:h.update((pack([q,a])+'\n').encode('ascii'))
    return h.hexdigest()
def check(b,pairs,negative,observations,select,seed=False,strict=False):
    need(__debug__,'keep Python checks enabled')
    sources=common(b)
    raw=visit(pairs)
    source=sources[-1]
    need(len(pairs)>negative and 0<=select<len(pairs)-negative,'bad selection')
    requests,expected=zip(*pairs,strict=True)
    def mismatch(found):
        return next((i for i,(x,y)in enumerate(zip(expected,found,strict=True))if x!=y),None)
    wire=None
    with TemporaryDirectory()as t:
        for level in (0,3):
            exe=Path(t)/('run'+str(level)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={level}',source,'-o',exe],check=True,timeout=150)
            for rev in (False,True):
                payload=('\n'.join(requests[::-1]if rev else requests)+'\n').encode('ascii')
                r=subprocess.run([exe],input=payload,capture_output=True,timeout=180,check=True)
                need(not r.stderr,r.stderr[:160])
                replies=r.stdout.decode('ascii').split('\n')
                need(replies.pop()==''and len(replies)==len(pairs),'broken wire')
                if rev:replies.reverse()
                h=visit(zip(requests,replies,strict=True))
                if wire is None:wire=h
                need(wire==h,'raw answer changed between builds or orders')
                if b==57:
                    replies=['refuse'if x.startswith('refuse ') else x for x in replies]
                bad=mismatch(replies)
                if bad is not None:raise ValueError((bad,requests[bad],expected[bad],replies[bad]))
                replies[select]='changed'
                need(mismatch(replies)==select,'missed control')
    control=dict(index=select+1,request=requests[select],answer=expected[select])
    out=dict(b=b or 57,folder=directories[b or 57],requests=len(requests),invalid=negative,
        levels=[0,3],orders=['forward','reverse'],source={x.name:sha(x)for x in sources},
        digest=raw,wirehash=wire,control=control,details=observations)
    data=(pack(out)+'\n').encode('ascii')
    target=here/'results'/('repair.json'if not b else f'rows{b}.json')
    if seed and not target.exists():
        target.parent.mkdir(exist_ok=True)
        with target.open('xb')as f:f.write(data)
    if strict or target.exists():need(target.read_bytes()==data,'saved record changed')
    sys.stdout.buffer.write(data)
if __name__=='__main__':
    from letters import cases as mail
    from invoice import cases as invoice
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('card',choices=['repair',*map(str,directories)])
    p.add_argument('--check',action='store_true')
    p.add_argument('--seed',action='store_true')
    x=p.parse_args()
    b=int(x.card)if x.card!='repair'else 0
    check(b,*(mail if b<60 else invoice)(b),seed=x.seed,strict=x.check)
