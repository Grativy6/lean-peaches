"""Check five fixed-panel theorems against the published Workshop 51 source."""
from pathlib import Path
import hashlib, os, subprocess, tempfile, re
arc=Path(__file__).resolve().parent
src=arc.parent
def need(q,n):
    if not q: raise ValueError(n)
old=(src/'BeforeOne.lean').read_text()
need(hashlib.sha256(old.encode()).hexdigest()=='5e60dcdc1ec8afd15819bf09cf05af486c602b66e447aa8cca38e142ccb2dc1a','source')
need(old.count("if_neg")==2,'expected exactly two deprecated names')
names=["BeforeOne.Desk."+x for x in ("upper","build","fixed_iff","seventeen","forty_two")]
lamp=(arc/"FixedLamps.lean").read_bytes()
print("FixedLamps.lean",hashlib.sha256(lamp).hexdigest())
with tempfile.TemporaryDirectory(prefix='before-one-current-') as temp:
    d=Path(temp)
    env=dict(os.environ,LEAN_PATH=temp+":"+os.environ["LEAN_PATH"],LEAN_NUM_THREADS="2")
    def run(*cmd):
        p=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True,timeout=300)
        need(p.returncode==0,(p.stdout+p.stderr)[-1500:])
        return p.stdout
    v=run('lean','--version')
    need('4.37.0-rc1' in v,v)
    print(v.strip())
    (d/'BeforeOne.lean').write_text(old.replace('if_neg','ite_eq_right'))
    (d/'FixedLamps.lean').write_bytes(lamp)
    (d/'Check.lean').write_text('import FixedLamps\n'+''.join('#print axioms '+x+'\n' for x in names))
    for mod in ['BeforeOne','FixedLamps','Check']:
        log=run('lean','-j1','-s65536','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean')
    for n in names:
        s=next(x for x in log.splitlines() if x.startswith("'"+n+"' "))
        need('does not depend on any axioms' in s or ('depends on axioms: [' in s and set(s.split('[')[1].split(']')[0].split(', '))<={'propext','Classical.choice','Quot.sound'}),n)
        print(s)
    export=d/'one.ndjson'
    with export.open('xb') as out:
        subprocess.run(['leanexport','Check','--',*names],cwd=d,env=env,stdout=out,check=True,timeout=300)
    def sha():
        with export.open('rb') as f:return hashlib.file_digest(f,"sha256").hexdigest()
    digest=sha()
    print(export.stat().st_size,digest)
    first=run('leanchecker','--from-export',export.name)
    need('Lean default kernel accepts' in first,first)
    print(first.strip())
    log=run('lean4lean','-v','--import',export.name).splitlines()
    got={s.split('adding thmDecl ',1)[1].split()[0] for s in log if 'adding thmDecl ' in s}
    need(set(names)<=got and log[-1].startswith('checked '),set(names)-got)
    need(sha()==digest,'changed bytes')
    print(log[-1])
    print('PASS',len(names),'named targets after two temporary spelling updates')
