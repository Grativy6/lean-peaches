"""Replay named declarations in the supplied module order. Requires only Lean and Std."""
import hashlib, os, re, sys, subprocess, tempfile
from pathlib import Path

if not __debug__: raise SystemExit('Use ordinary Python, without -O.')
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def run(*cmd,stream=subprocess.PIPE):
    p=subprocess.run(cmd,cwd=tmp,env={**os.environ,'LEAN_PATH':str(tmp)},stdout=stream,stderr=subprocess.PIPE)
    if p.returncode or p.stderr:
        raise RuntimeError((cmd[0],p.returncode,(p.stdout or b'')[-2500:].decode(),p.stderr[-1500:].decode()))
    return (p.stdout or b'').decode()
def public(src):
    stack=[]
    for l in src.splitlines():
        line=l.strip()
        if line.startswith('namespace '):stack.append(line.split()[1])
        if line.startswith('end ') and stack and stack[-1]==line.split()[1]:stack.pop()
        m=re.match(r'^theorem ([^\s({:\[]+)',l)
        if m: yield '.'.join(stack+[m[1]])
    assert not stack,stack

here=Path(__file__).resolve().parent
sources=[here.parent/'pie-fair/original/PieFair.lean',
         here.parent/'christmas-councils/three/lean/Triangle.lean',
         here/'Bell.lean',here/'BellBridge.lean',here/'Lane.lean',here/'Covers.lean']
if sys.argv[1:] not in ([],['--dual']):raise SystemExit("Usage: python3 verify.py [--dual]")
with tempfile.TemporaryDirectory() as dest:
    tmp=Path(dest)
    version=run('lean','--version').strip()
    print(version,flush=True)
    assert '4.37.0-rc1' in version
    names=[]
    for p in sources:
        s=p.read_text()
        assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide)\b',s)
        thms=list(public(s))
        assert thms,p
        names+=thms
        (tmp/p.name).write_bytes(p.read_bytes())
        run('lean','-j2','-DwarningAsError=true','-o',p.stem+'.olean',p.name)
        print('PASS',p.name,len(thms),digest(p),flush=True)
    check=''.join('import '+p.stem+'\n' for p in sources)+''.join('#print axioms '+n+'\n' for n in names)
    (tmp/'Audit.lean').write_text(check)
    output=run('lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean')
    assert len(output.splitlines())==len(names)==len(set(names))
    for n,line in zip(names,output.splitlines()):
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        assert m and m[1]==n,line
        assert not m[2] or set(m[2].split(', '))<= {'propext','Classical.choice','Quot.sound'}
    print(output,end='')
    print('Lean accepted',len(names),'named results, including',len(names)-28,'from this study.')
    if '--dual' not in sys.argv: sys.exit(0)
    export=tmp/'all.ndjson'
    with export.open('xb') as f:run('leanexport','Audit','--',*names,stream=f)
    h=digest(export)
    assert 'Lean default kernel accepts' in run('leanchecker','--from-export',str(export))
    replay=run('lean4lean','-v','--import',str(export))
    added={l.split('adding thmDecl ',1)[1].split()[0] for l in replay.splitlines() if 'adding thmDecl ' in l}
    assert set(names)<=added and digest(export)==h
    print('PASS leanchecker and lean4lean,',len(names),'public theorems, same export',h)
