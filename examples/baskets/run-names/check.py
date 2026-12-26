"""Product check on the two unmodified readers plus exact finite comparison controls."""
from pathlib import Path
import json, sys, subprocess
from itertools import product
from copy import deepcopy
from collections import Counter
from tempfile import TemporaryDirectory
from hashlib import sha256
from verify import run, require, LEAN, ROCQ, ROOT, PINS, digest

sys.path.insert(0,str(ROOT/'example'))
from run_identity import evaluate, read, scope, from_register, comparison, verdict, sample
if not __debug__:
    raise SystemExit('Run without -O')


def product_test():
    cases=json.loads((ROOT/'example/branchline-cases.json').read_bytes())['cases']
    js=json.loads(subprocess.check_output(['node',str(ROOT/'example/js/replay.mjs')],
                             input=json.dumps(cases).encode(),timeout=30))
    old=[evaluate(a) for a in cases]
    expected=['no','yes','open','no','open','no']
    assert len(js)==len(old)==len(expected)==6
    assert [a['second'] for a in old]==expected
    for a,b in zip(old,js):
        assert all(a[k]==b[k] for k in ('second','overlap','match'))
    target=scope(sample())
    snap=deepcopy(target)
    a=from_register(target,dict(S1='R017',S2='R017'))
    b=from_register(target,dict(S1='R017',S2='R042'))
    cases2=[([], 'open'),([a],'no'),([b],'yes'),([a,b],'open'),([b,a],'open'),
            ([a,a],'no'),([b,b],'yes')]
    for evidence,value in cases2:
        r=read(target,evidence)
        assert r['declared']=='yes' and r['secondMatchingExecution']==value
        assert r['conflict']==(a in evidence and b in evidence)
    for field in ['question','unit','revision','register','profile','case']:
        other=deepcopy(b)
        where=other['target']
        if field=='case':where['case']['B']='0/100'
        else:where[field]+='-changed'
        r=read(target,[other])
        assert r['outOfScope']==1 and r['secondMatchingExecution']=='open'
    for rows in ({},{'S1':'a','S2':''},{'S1':'a','S2':' '},{'S1':'a','S2':True},
                 {'S1':'a','S2':'a','S3':'a'}):
        try:from_register(target,rows)
        except ValueError:pass
        else:raise AssertionError('Invalid identity binding accepted')
    assert target==snap
    for x in cases:
        old=evaluate(x)
        for flags in [[],['same'],['different'],['same','different']]:
            obj=scope(x)
            out=read(obj,[comparison(obj,f) for f in flags])
            if old['second']=='no':assert out['secondMatchingExecution']=='no'
            if old['second']=='open':assert out['secondMatchingExecution']!='yes'
    # Same private event, incorrect register binding. This failure must be visible.
    assert read(target,[b])['secondMatchingExecution']=='yes'
    print('PASS both earlier readers matched the six supplied cases. Original separate case: yes.')
    print('PASS no comparison -> open; same -> no; different -> yes; both -> open with conflict.')
    print('PASS rejected stale or mismatched scope in six fields and five malformed bindings.')
    print('LIMIT a false accepted split still says yes. No record authenticates its own origin.')


def observation_sweep():
    # A proposed extra bit is usable precisely when every visible pair of
    # values licenses only one required answer. Try every two-by-two decoder.
    count=0
    for n in range(1,5):
        bits=list(product(range(2),repeat=n))
        for seen,truth,extra in product(bits,repeat=3):
            key=list(zip(seen,extra))
            feasible=any(all(((d>>(2*x+y))&1)==v for (x,y),v in zip(key,truth)) for d in range(16))
            predicted=all(key[i]!=key[j] or truth[i]==truth[j] for i,j in product(range(n),repeat=2))
            assert feasible==predicted
            count+=1
    print('PASS',count,'proposed refinements against a search over all 16 binary decoders.')


def exhaust():
    tally=Counter()
    for n in range(1,5):
        for truth in product(range(3),repeat=n):
            for labels in product(range(3),repeat=n):
                pairs=list(product(range(n),repeat=2))
                views={}
                for i,j in pairs:
                    views.setdefault((labels[i],labels[j]),set()).add(truth[i]==truth[j])
                aliases=any(truth[i]==truth[j] and labels[i]!=labels[j] for i,j in pairs)
                merged=any(truth[i]!=truth[j] and labels[i]==labels[j] for i,j in pairs)
                exact=all(len(x)==1 for x in views.values())
                # A decoder of arbitrary labels can learn that different labels
                # stand for the same event. Direct equality cannot.
                assert exact==(not merged)
                direct=all((labels[i]==labels[j])==(truth[i]==truth[j]) for i,j in pairs)
                assert direct==(not aliases and not merged)
                tally['direct' if direct else 'needs map' if exact else 'lost']+=1
    assert sum(tally.values())==sum(9**n for n in range(1,5))
    print('PASS',sum(tally.values()),'ordered run/tag maps with three values per field:',dict(tally))


def calls():
    rows=[]
    for m,o,r,d in product(range(2),range(3),range(2),range(2)):
        # Independent rule table, rows ordered by claims (00,01,10,11).
        table=((0,0,1,0),(1,1,1,1),(0,2,1,0)) if m else ((1,1,1,1),)*3
        y=table[o][2*r+d]
        assert verdict(bool(m),o,bool(r),bool(d))==y
        bits=['false','true']
        rows.append((f'Decide {bits[m]} {o} {bits[r]} {bits[d]}',y))
    for i in range(21):
        rows.append((f'power {i}',1<<i))
    return rows


def cross(d,lean):
    if lean:
        import shutil
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name in [*PINS,'RunNames']:
            f=LEAN if name=='RunNames' else ROOT/'lean/pinned'/(name+'.lean')
            if name in PINS:require(digest(f)==PINS[name],'source revision')
            shutil.copyfile(f,d/f.name)
            run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',f.name)
        header='import RunNames\nopen RunNames\n'
        cmd=['lean','-j2','Grid.lean']
        def check(i,k,y):return f'example : {k} = {y} := rfl\n'
    else:
        (d/ROCQ.name).write_bytes(ROCQ.read_bytes())
        run(d,'rocq','c','-q',ROCQ.name)
        header='From Stdlib Require Import NArith.\nRequire Import RunNames.\n'
        cmd=['rocq','c','-q','Grid.v']
        def check(i,k,y):
            if k.startswith('power '):
                return (f'Example cell{i} : N.of_nat ({k}) = {y}%N. '
                        'Proof. unfold power. rewrite Nat2N.inj_pow. reflexivity. Qed.\n')
            return f'Example cell{i} : {k} = {y}. Proof. reflexivity. Qed.\n'
    rows=calls()
    for wrong in [False,True]:
        data=header+''.join(check(i,k,2 if wrong and k=='Decide true 2 false false' else y)
                            for i,(k,y) in enumerate(rows))
        (d/cmd[-1]).write_bytes(data.encode())
        msg=run(d,*cmd,error=wrong)
        if wrong:require('Grid.' in msg, msg[:300])
        print('REJECT altered missing-evidence result' if wrong else 'PASS 24 exact verdict cells and widths 0 through 20',
              cmd[-1],sha256(data.encode()).hexdigest())


if __name__=='__main__':
    product_test()
    exhaust()
    observation_sweep()
    for lean in (True,False):
        with TemporaryDirectory() as td:cross(Path(td),lean)
