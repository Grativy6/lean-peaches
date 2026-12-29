"""Build the two real-arithmetic checks and re-read a single Lean export."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,re,hashlib,os
here=Path(__file__).resolve().parent
def need(ok,s):
    if not ok:raise ValueError(s)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
names=['twin_ratio','plus_root','two_polynomials','thirty_iff','edges_iff']
def run(*cmd,stream=None,fail=''):
    p=subprocess.run(cmd,cwd=tmp,stdout=stream or subprocess.PIPE,stderr=subprocess.PIPE,env=env,timeout=600)
    text=((p.stdout or b'')+p.stderr).decode('utf8',errors='replace')
    if fail:need(p.returncode>0 and fail in text and not re.search('unknown identifier|not found|missing file',text,re.I),text[:1000])
    else:need(p.returncode==0,text[:1400])
    return text
with TemporaryDirectory(prefix='thirty-')as folder:
    tmp=Path(folder)
    env=dict(os.environ,LEAN_PATH=folder+os.pathsep+os.environ['LEAN_PATH'],LEAN_NUM_THREADS='2')
    for f in ('Thirty.lean','Thirty.v'):
        source=here/f
        body=source.read_text(encoding='utf8')
        need(not re.search(r'\b(sorry|axiom|admit|admitted|parameter|abort|native_decide|native_compute|unsafe|extern)\b',body,re.I),f)
        need(re.findall(r'^(?:theorem|Theorem) (\w+)',body,re.M)==names,f)
        print(f,digest(source),flush=True)
        (tmp/f).write_bytes(source.read_bytes())
    print(run('lean','--version').strip(),run('rocq','--version').splitlines()[0])
    v=run('rocq','compile','-q','Thirty.v')
    print(v.strip())
    need(v.count('Axioms:')==5 and set(re.findall(r'^(\w+\.\w+)\s*:',v,re.M))=={
        'ClassicalDedekindReals.sig_not_dec','ClassicalDedekindReals.sig_forall_dec',
        'FunctionalExtensionality.functional_extensionality_dep'},'Rocq assumption report')
    run('rocqchk','-silent','Thirty')
    print('PASS rocqchk with standard library and five real-number assumption reports.',flush=True)
    t=run('lean','--trust=0','-j2','-DwarningAsError=true','-o','Thirty.olean','Thirty.lean')
    print(t.strip(),flush=True)
    expected=['Thirty.'+n for n in names]
    need(re.findall(r"'([^']+)' depends on axioms:",t)==expected and t.count('[propext, Classical.choice, Quot.sound]')==5,'Lean reports')
    bad='import Thirty\nopen Thirty\nexample (t : ℝ) (ht : 0 < t) : count t = 30 ↔ t = Real.goldenRatio := thirty_iff t ht\n'
    (tmp/'Wrong.lean').write_text(bad)
    run('lean','--trust=0','Wrong.lean',fail='Type mismatch')
    wrong='From Stdlib Require Import Reals.\nRequire Import Thirty.\nOpen Scope R_scope.\nExample wrong (t:R) (ht:0<t) : count t=30%nat <-> t=g.\nProof. exact (thirty_iff t ht). Qed.\n'
    (tmp/'Wrong.v').write_text(wrong)
    run('rocq','compile','-q','Wrong.v',fail='expected to have type')
    print('REJECT control in Lean and Rocq: dropping the reciprocal changes the claim.',flush=True)
    file=tmp/'Thirty.ndjson'
    with file.open('xb')as stream:run('leanexport','Thirty','--',*expected,stream=stream)
    h=digest(file)
    need('Lean default kernel accepts'in run('leanchecker','--from-export',file),'kernel')
    ops=run('lean4lean','-v','--import',file)
    got={line.split()[2] for line in ops.splitlines() if line.startswith('adding thmDecl ')}
    need(set(expected)<=got and digest(file)==h,'shared export')
    print('PASS leanchecker and lean4lean on the same export',h,file.stat().st_size,'bytes, five named results.')
