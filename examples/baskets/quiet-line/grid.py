"""Close the concrete Rust/Python interface against reductions in Lean and Rocq."""
from bench import earlier,query,indices
from test_receipt import ledger
from compare import build,send,visit,isolate,here,need
from receipt import make
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
import hashlib,shutil,sys
# B18 and the new result both call their verifier verify.py. Bind this one by path.
local=isolate(here/'verify.py')
base,pins,run,sha=local.base,local.pins,local.run,local.sha

def examples():
    for n in range(3):
        policies=list(earlier.all_rules(n))
        for l in earlier.partial(n):
            if not earlier.fits(policies,l):continue
            for s in indices(n):
                yield n,l,s,(s+len(l))%2,(s//2)%2
    for l in [((3,2),),((3,2),(4,0)),((3,2),(28,0)),((31,2),)]:
        for s in (0,3,28,31):
            for p,q in [(0,0),(1,0),(0,1),(1,1),(2,1)]:yield 5,l,s,p,q

def view(m):
    result='empty'
    for i in range(5):
        if (m>>i)&1:result=f'(Join (Retired.singleton {i}) {result})'
    return result

def render(grid,replies,lean,bad=False):
    rows=['import Faces','open RunNames Retired CompleteTable Keep QuietLine']if lean else [
        'From Stdlib Require Import List Arith.','Require Import RunNames Retired CompleteTable Keep Window Faces.','Import ListNotations.']
    def vector(xs):return '['+(', ' if lean else '; ').join(map(str,xs))+']'
    for k,((n,l,s,p,q),ans) in enumerate(zip(grid,replies,strict=True)):
        assert ans.startswith('ok ')
        value=list(map(int,ans.split()[1:]))
        cert=make(ledger(n,s,l))
        (x,u),(y,v)=cert['anchors']
        short=f'(mini {view(x)} {u} {view(y)} {v})'
        book='noRows'
        for t,g in reversed(l):book=f'(post {view(t)} {g} {book})'
        cap=f'(count {n} {view(s)})'
        lo,hi,d,peak,a,b,h=value
        need(cert['range']==[lo,hi] and d==hi-lo and h==s.bit_count()-a-b,(k,ans))
        if bad:h+=1
        expect=[lo,hi,d,peak,a,b,h,lo,hi,cert['slack'],cert['outside'],d]
        inputs=[f'lower {n} {book} {view(s)}',f'upper {n} {book} {view(s)}',f'Width {n} {book} {view(s)}',
            f'addN {cap} (Width {n} {book} {view(s)})',
            f'InterimA {n} {book} {p} {view(s)}',f'InterimB {n} {book} {p} {q} {view(s)}',
            f'subN (Width {n} {book} {view(s)}) (addN {p} {q})',
            f'lower {n} {short} {view(s)}',f'upper {n} {short} {view(s)}',
            f'Slack {n} {view(x)} {u} {view(y)} {v}',f'Outside {n} {view(x)} {view(y)} {view(s)}',
            f'Price {n} {view(x)} {u} {view(y)} {v} {view(s)}']
        body=vector(inputs)+' = '+vector(expect)
        rows.append(f'example : {body} := rfl' if lean else f'Example row{k} : {body}. Proof. reflexivity. Qed.')
        if bad:break
    return '\n'.join(rows)+'\n'

def check(grid,answers,lang):
    lean=lang=='lean';suffix='.lean'if lean else'.v'
    with TemporaryDirectory() as td:
        d=Path(td)
        for stem in (['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep','Window','Faces']:
            root=here if stem in ('Window','Faces')else base/lang if stem=='Keep'else base/lang/'pinned'
            f=root/(stem+suffix)
            if root!=here:need(sha(f)==pins[f.name],stem)
            shutil.copyfile(f,d/f.name)
            if lean:run(d,'lean','-j2','-DwarningAsError=true','-o',stem+'.olean',f.name)
            else:run(d,'rocq','c','-q',f.name)
        for bad in [False,True]:
            f=d/('Probe'+suffix)
            f.write_text(render(grid,answers,lean,bad),encoding='utf8',newline='\n')
            args=['lean','-j2','-DwarningAsError=true',f.name]if lean else ['rocq','c','-q',f.name]
            msg=run(d,*args,bad=bad)
            if bad:need(('Probe.lean:3:'if lean else 'Probe.v", line 4,')in msg,msg[:400])
            print('REJECT altered hold' if bad else 'PASS 302 vectors',lang,sha(f),flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Keep assertions enabled.')
    grid=list(examples());need(len(grid)==302,'population')
    commands=[query(n,s,p,q,l) for n,l,s,p,q in grid]
    with TemporaryDirectory() as td:
        replies=[send(build(td,here/'reader.rs',k),commands)for k in [0,3]]
        need(replies[0]==replies[1],'builds')
        hashv=hashlib.sha256();visit(hashv,commands,replies[0])
        print('PASS both builds on',len(grid),'inputs, 12 values each including ticket fields',hashv.hexdigest())
    for lang in ['lean','rocq']:check(grid,replies[0],lang)
