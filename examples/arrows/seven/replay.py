"""Python 3.11+, Lean 4.37.0-rc1. Uses a fresh directory and no Mathlib."""
from pathlib import Path
import tempfile,sys,os,subprocess,shutil,hashlib
import concurrent.futures
import generate

HERE=Path(__file__).resolve().parent

def check(root,jobs,both,seven=False):
    env=dict(os.environ,LEAN_PATH=str(root))
    if seven:
        paths=[str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH","").split(os.pathsep) if x]
        env["LEAN_PATH"]=os.pathsep.join([str(root)]+paths)
    def run(*args,dest=None):
        result=subprocess.run(args,cwd=root,env=env,text=True,encoding='utf-8',stdout=dest or subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode:
            print(str(args[:3]), (result.stdout or '')[:900], flush=True)
            result.check_returncode()
        return result.stdout or ''
    def build(n):
        s=run('lean','-j1','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        if 'sorryAx' in s:raise ValueError(n)
        print(n,'ok',flush=True)
        return s
    print(run('lean','--version').strip())
    if seven:
        names=[]
        for n in ('Seven','Split'):
            shutil.copyfile(HERE/(n+'.lean'),root/(n+'.lean'))
            names.extend('Seven.'+line.split()[1] for line in
                (root/(n+'.lean')).read_text(encoding='utf-8').splitlines() if line.startswith('theorem '))
            build(n)
        (root/'Collected.lean').write_text('import Split\n'+''.join('#print axioms '+s+'\n' for s in names))
    else:
        shutil.copyfile(HERE/'FiniteCheck.lean',root/'FiniteCheck.lean')
        modules,names=generate.generate(root)
        build('FiniteCheck')
        build('Frames')
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(build,modules))
    audit=build('Collected')
    for name in names:
        line=next(s for s in audit.splitlines() if s.startswith("'"+name+"' "))
        if 'depends on axioms:' in line:
            assert set(line.split('[')[1].split(']')[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
        else: assert 'does not depend on any axioms' in line
    print('Axiom checks passed for',len(names),'finite claims.',flush=True)
    if not both:return
    p=root/'proof.ndjson'
    with p.open("xb") as out:run('leanexport','Collected','--',*names,dest=out)
    with p.open('rb') as f:print('Export SHA-256',hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
    print(run('leanchecker','--from-export',p).strip(),flush=True)
    s=run('lean4lean','-v','--import',p)
    checked={x.split()[2] for x in s.splitlines() if x.startswith('adding thmDecl ')}
    assert set(names)<=checked
    print('lean4lean',s.splitlines()[-1],flush=True)
    print('Both checkers accepted all',len(names),'finite claims.',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    with tempfile.TemporaryDirectory(prefix='check-six-') as scratch:
        check(Path(scratch),2,'--both' in sys.argv,'--seven' in sys.argv)
