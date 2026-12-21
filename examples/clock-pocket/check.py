"""Optional kernel replays. 'lean Nineteen.lean' alone needs only Lean 4."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE=Path(__file__).resolve().parent


def run(root,bridge):
    env=dict(os.environ)
    deps=[str(Path(x).resolve()) for x in env.get('LEAN_PATH','').split(os.pathsep) if x] if bridge else []
    env['LEAN_PATH']=os.pathsep.join([str(root)]+deps)
    folders=[HERE]+([HERE.parent/f for f in ['pace-handoff','quiet-vote','clock-weights']] if bridge else [])
    def cmd(*args,out=None):
        p=subprocess.run(args,cwd=root,env=env,stdout=out or subprocess.PIPE,
                         text=True,encoding='utf-8',errors='replace')
        if p.returncode and p.stdout:
            print(p.stdout)
        p.check_returncode()
        return p.stdout or ''
    print(cmd('lean','--version').strip())
    done=set()
    names=[]
    def compile_module(m):
        if m in done or (bridge and m.startswith('Mathlib.')):
            return
        paths=[p/(m+'.lean') for p in folders if (p/(m+'.lean')).is_file()]
        assert len(paths)==1 and m not in ['Comparison','Deadline','OneSpare','Benchmark','PaceMeaning'],m
        src=paths[0]
        lines=src.read_text(encoding='utf-8').splitlines()
        for line in lines:
            if line.startswith('import '):
                assert m!='Nineteen'
                for dep in line.split()[1:]:
                    compile_module(dep)
        shutil.copyfile(src,root/src.name)
        result=cmd('lean','-j2','-DwarningAsError=true','-o',m+'.olean',src.name)
        if m in ('Nineteen','ShortBridge'):
            for line in lines:
                if not line.startswith('theorem '):
                    continue
                name=m+'.'+line.split()[1]
                receipt=next(x for x in result.splitlines() if x.startswith("'"+name+"' "))
                if m=='Nineteen':
                    assert receipt.endswith('does not depend on any axioms'), receipt
                elif 'depends on axioms:' in receipt:
                    assert set(receipt.split('[')[1].split(']')[0].split(', ')) <= {
                        'propext','Classical.choice','Quot.sound'}
                else:
                    assert receipt.endswith('does not depend on any axioms')
                names.append(name)
                print(receipt)
        done.add(m)
    entry='ShortBridge' if bridge else 'Nineteen'
    compile_module(entry)
    assert len(names)==(11 if bridge else 7)
    if not bridge:
        assert done=={'Nineteen'}
    proof=root/'tiny.ndjson'
    with proof.open('xb') as f:
        cmd('leanexport',entry,'--',*names,out=f)
    with proof.open('rb') as f:
        print('Proof SHA-256',hashlib.file_digest(f,'sha256').hexdigest())
    print(cmd('leanchecker','--from-export',proof).strip())
    lines=cmd('lean4lean','-v','--import',proof).splitlines()
    checked={line.split()[2] for line in lines if line.startswith('adding thmDecl ')}
    assert set(names)<=checked
    print('lean4lean',lines[-1])
    print('Both checkers accepted',len(names),'selected theorems.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bridge',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='short-clock-') as d:
        run(Path(d),args.bridge)
