"""Enumerate all admitted histories independently of the Rust state update."""
from itertools import product,islice
from collections import Counter,defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt):
    src=Path(__file__).resolve().parent/'rust/dispatch.rs'
    exe=d/f'reader{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print('dispatch.rs',sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies

def label(n,i,b):
    j=(i+(1 if b else -1))%n
    return (1<<i)|(1<<j)

def packed(n,mode,labels):
    return ' '.join([str(n),mode,*['-' if x is None else str(x) for x in labels]])

def scripts(n,i,mode,t):
    if mode=='free':yield from product((0,1),repeat=t)
    else:
        for b in (0,1):
            if mode=='clockwise' and b==0:continue
            if '/' in mode and not int(mode.split('/')[b])>>i&1:continue
            yield tuple((b^(k%2)) if mode=='alternate' else b for k in range(t))

def pools(n,mode,t):
    # Derive every possible prefix observation by masking complete records.
    out=defaultdict(int)
    for i in range(n):
        for s in scripts(n,i,mode,t):
            for obs in product(*[(None,label(n,i,b)) for b in s]):
                for r in range(t+1):out[obs[:r]]|=1<<i
    return out

def reference(n,mode,t):
    packets=pools(n,mode,t)
    labels=[None]+[k for k in range(1<<n) if k.bit_count()==2]
    for obs in product(labels,repeat=t):
        yield packed(n,mode,obs),' '.join(str(packets.get(obs[:r],0)) for r in range(t+1))

def compare(exes,tests):
    it=iter(tests)
    cnt=0
    while batch:=list(islice(it,4096)):
        msgs=[m for m,_ in batch]
        expected=[a for _,a in batch]
        for exe in exes:
            vals=call(exe,msgs)
            if vals!=expected:
                k=next(j for j,z in enumerate(vals) if z!=expected[j])
                raise ValueError((msgs[k],vals[k],expected[k]))
        cnt+=len(msgs)
    return cnt

def seventeen():
    # All fresh direction histories at index 0. For nonempty observations
    # the source must be a shared endpoint of every seen edge.
    hist=Counter()
    for choice in product((3,65537),repeat=17):
        seen=(1<<17)-1
        log=[str(seen)]
        for pair in choice:
            seen&=pair
            log.append(str(seen))
        hist[seen.bit_count()]+=1
        yield packed(17,'free',choice),' '.join(log)
    check(hist=={1:131070,2:2},hist)
    print('PASS 17 visible shipments at receipt 1, final candidate counts',sorted(hist.items()))

def check_watch():
    # A direct histogram, independent of the recurrence used in the proofs.
    cases=0
    for t in range(9):
        for w in range(1<<t):
            r=w.bit_count()
            amb=0
            for s in range(1<<t):
                endpoints=(1<<5)-1
                for k in range(t):
                    if w>>k&1:endpoints&=label(5,2,(s>>k)&1)
                amb+=int(endpoints.bit_count()>1)
            check(amb==(2**t if r==0 else 2*2**(t-r)),(t,w,amb))
            cases+=1
    print('PASS',cases,'watch schedules through eight deliveries.')

def edges():
    mx=2**64-1
    pair=1+2**63
    yield '64 free',str(mx)
    yield f'64 held {pair} - {pair}',f'{mx} {pair} {pair} {pair}'
    yield f'64 free {pair} 3',f'{mx} {pair} 1'
    yield packed(64,'alternate',[None]*1024),' '.join([str(mx)]*1025)
    yield '5 free 3 12 3','31 3 0 0'
    yield '5 free 5','31 0'
    yield '5 free 3 17','31 3 1'
    yield '5 held 3 17','31 3 0'
    yield '5 alternate 3 - 3','31 3 3 3'
    yield '5 alternate 3 3','31 3 0'
    yield '5 clockwise 3','31 1'
    yield '5 29/31 3 3','31 1 1'
    yield '5 0/0 -','0 0'
    bad=['','5','0 free','3 unknown','2 held 3','65 free 3','4 0//1 3','4 16/1',
         '5 free 0','5 free 1','5 free 7','5 free 33','5 free 03','5 free +3',
         '5 free ١','5 held -1','5 held 18446744073709551616','03 free 3',
         '3 free '+'- '*1025]
    yield from ((msg,'invalid') for msg in bad)

if __name__=='__main__':
    with TemporaryDirectory() as td:
        exes=[build(Path(td),opt) for opt in (0,3)]
        total=compare(exes,edges())
        print('PASS',total,'boundary, scope, impossible and malformed examples.')
        for n in (3,4,5):
            count=sum(compare(exes,reference(n,m,4)) for m in
                      ['free','held','alternate','clockwise'])
            total+=count
            print('PASS',count,'all four-observation inputs for',n,'receipts across four rules.',flush=True)
        sub=sum(compare(exes,reference(3,f'{x}/{y}',3)) for x in range(8) for y in range(8))
        print('PASS',sub,'observations across all 64 restricted held scopes at three.')
        total+=sub+compare(exes,seventeen())
        print('PASS',total,'messages per build. Traces include the initial state.')
        check_watch()
