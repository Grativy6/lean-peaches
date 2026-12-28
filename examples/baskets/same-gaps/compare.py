"""Replay a comparison with the original Rust process. Measurements are local and synthetic."""
from four import *
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess,sweep,pivots
dirs=dict(enumerate('sunflower-gaps one-bend gentlest-turn room-to-spare five-corners two-midpoints bend-trace'.split(),69))
names=dict(enumerate('gaps lines transversals strip aperture corners arms'.split(),69))
def inputs(b):
    folder=desk/dirs[b]
    return [here/'four.py',here/'compare.py',here/'pivots.py',here/'sweep.py',csvfile,
        folder/'examples/70-32.csv',folder/(names[b]+'.rs')]
def pack(obj):
    return json.dumps(obj,separators=(',',':'),sort_keys=True,ensure_ascii=True)
def digest(x):return hashlib.sha256(x).hexdigest()
def invalid(b):
    invalid=['x,1','1,2\n1,2','20000,0','2,2,2','\n','1,']
    if b>=71:invalid.append(''if b!=72 else'0,0\n3,4')
    if b>=74:
        for i in pivots.anchors:
            x,y=P[i];invalid.append(sweep.row(sweep.changed(i,(x,y+1))))
    return invalid
def samekey(b,pts,lines):
    if b<74:return sweep.observe(b,pts,lines)
    data=[tuple(map(int,t.split()))for t in lines.splitlines()]
    need([v[0]for v in data]==list(range(1001)),'width order')
    return data
def main(b):
    recipe=inputs(b)
    need(sha(recipe[-2])==sha(csvfile),'changed coordinate source')
    cases=list(sweep.samples(b)if b<74 else pivots.samples())
    expected=[sweep.result(b,p)if b<74 else pivots.calculate(b,p)for p in cases]
    commands=[sweep.row(p)for p in cases]
    wrong=invalid(b)
    n=len(cases)
    target=1 if b in (74,75)else 0
    oracle=hashlib.sha256()
    for q,r in zip(commands+wrong,expected+['invalid']*len(wrong),strict=True):
        oracle.update((pack([q,r])+'\n').encode())
    wire=None
    with TemporaryDirectory()as td:
        for level in (0,3):
            out=Path(td)/('reader'+str(level)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={level}',recipe[-1],'-o',out],
                check=True,timeout=130)
            for rev in (False,True):
                results=[None]*(n+len(wrong));raw=[None]*len(results)
                req=commands+wrong
                for i in (reversed(range(len(req)))if rev else range(len(req))):
                    p=subprocess.run([out],input=req[i].encode(),timeout=60,capture_output=True)
                    raw[i]=[p.returncode,p.stdout.decode(),p.stderr.decode()]
                    if i>=n:
                        need(p.returncode==2 and not p.stdout,('accepted invalid request',b,i,req[i]))
                        results[i]='invalid'
                    else:
                        need(p.returncode==0 and not p.stderr,('return',b,i,p.returncode,p.stderr[:90]))
                        results[i]=samekey(b,cases[i],raw[i][1])
                hx=digest(pack(raw).encode('ascii'))
                if wire is None:wire=hx
                need(wire==hx,'raw output varied across runs')
                wanted=expected+['invalid']*len(wrong)
                def locate():return next((j for j,(x,y)in enumerate(zip(results,wanted,strict=True))if x!=y),None)
                bad=locate()
                if bad is not None:
                    raise ValueError(('first differing request',b,bad,str(results[bad])[:190],str(wanted[bad])[:190]))
                results[target]='changed'
                need(locate()==target,'comparison control')
    if b<74:
        sample=expected[0];summary=dict(reference=sample,modified=expected[4],inputs=n)
    else:
        sample=list(expected[target][500])
        summary=dict(inputs=n,settings=1001,reference=pivots.highlights(b,expected[0]),
            extra=pivots.highlights(b,expected[1]),removed=pivots.highlights(b,expected[2]),
            matchOriginal=sum(x==expected[0]for x in expected),distinctOutputs=len(set(digest(pack(x).encode())for x in expected)))
    return dict(b=b,folder=dirs[b],levels=[0,3],orders=['forward','reverse'],source={p.relative_to(desk).as_posix():sha(p)for p in recipe},
        requests=n+len(wrong),invalid=len(wrong),digest=oracle.hexdigest(),wirehash=wire,details=summary,
        control=dict(index=target+1,answer=sample,fieldDigest=digest(commands[target].encode())))
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('basket',type=int,choices=list(dirs))
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    result=(pack(main(a.basket))+'\n').encode()
    if a.check:need((here/'results'/f'rows{a.basket}.json').read_bytes()==result,'result drift')
    sys.stdout.buffer.write(result)
