"""Replay from source, Python >= 3.10. Requires lean, rocq and rocqchk.
Use --dual for Lean's optional external checkers and --mutate for negative tests.
The common bodies are present literally in both modules, without code generation.
"""
import argparse, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
base = Path(__file__).resolve().parent
rk = ['Capacity','Labels','BlindReview','Roll','SameB']
laws = ['MinimumLaw','NamingLaw','JoinLaw','OfferLaw','FusionLaw']

def run(dir, args, *, bad=False, env=None):
    result = subprocess.run(args, cwd=dir, capture_output=True, text=True, env=env)
    msg = result.stdout + result.stderr
    if bad and result.returncode and 'error' in msg.lower():
        return msg
    if bad or result.returncode or re.search(r'(?i)warning:|admitted|sorryAx',msg):
        raise RuntimeError(f'Unexpected result {result.returncode} for {args!r}\n{msg[-1300:]}')
    return msg

def bodies():
    s = (base/'common/Review.terms').read_bytes()
    blocks = re.split(rb'(?m)^@@ (\w+)\n',s)
    assert not blocks[0] and len(blocks)==33
    pairs = list(zip(blocks[1::2], blocks[2::2]))
    assert len({nm for nm,_ in pairs})==16
    for sub,post,kw,tail in [('lean','lean',b'def',b'\n'), ('rocq','v',b'Definition',b'.\n')]:
        src=(base/sub/('SameB.'+post)).read_bytes()
        for name,body in pairs:
            header = re.compile(rb'(?m)^'+kw+b' '+name+rb' : [^\n]+ :=\n')
            match = list(header.finditer(src))
            if len(match)!=1 or not src[match[0].end():].startswith(body+tail):
                raise ValueError(f'Body mismatch in {sub} at {name!r}')
        for law in laws:
            theorem = re.sub(r'([a-z])([A-Z])',r'\1_\2',law).lower()
            assert re.search(r'(?im)^theorem '+theorem+r' : '+law+r'( := by|\.)$',src.decode())
    print(f'{len(pairs)} shared terms identical in Lean and Rocq, including all five law statements.')
    print('Contract SHA-256',sha256(s).hexdigest())
    print(', '.join(n.decode() for n,_ in pairs))

def lean(dual):
    return run(base,[sys.executable,'-B','lean/verify.py']+(['--dual'] if dual else []))

def rocq():
    out = [run(base,['rocq','--version']).strip()]
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        names=[]
        for name in rk:
            src=(base/'rocq'/(name+'.v')).read_bytes()
            if re.search(rb'\b(Admit|Admitted|admit|Axiom|Axioms|Parameter|Parameters|native_compute|Abort|Unsafe)\b',src):
                raise ValueError(f'Unexpected escape in {name}')
            (root/(name+'.v')).write_bytes(src)
            out.append(name+'.v SHA-256 '+sha256(src).hexdigest())
            run(root,['rocq','c','-q',name+'.v'])
            for nm in re.findall(r'(?m)^ *(?:Theorem|Lemma|Corollary|Example) +(\w+)',src.decode()):
                names.append(name+'.'+('RollFacts.' if name=='Roll' else '')+nm)
        audit='Require Import '+' '.join(rk)+'.\n'+''.join('Print Assumptions '+nm+'.\n' for nm in names)
        (root/'Assumptions.v').write_text(audit)
        log=run(root,['rocq','c','-q','Assumptions.v'])
        if log.count('Closed under the global context')!=len(names) or 'Axioms:' in log:
            raise RuntimeError(log)
        out.append(f'Print Assumptions confirmed {len(names)} named results closed under the global context.')
        out.extend(names)
        run(root,['rocqchk','-silent']+rk)
        out.append('rocqchk accepted all five modules with dependencies.')
    return '\n'.join(out)

def mutate(lean_side):
    isL=lean_side
    label='Lean' if isL else 'Rocq'
    source=base/('lean' if isL else 'rocq')
    suf='lean' if isL else 'v'
    env=dict(os.environ)
    out=[]
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        if isL:
            env['LEAN_PATH']=tmp
            shutil.copyfile(source/'lean-toolchain',root/'lean-toolchain')
        def compile_file(stem,src,bad=False):
            filename=stem+'.'+suf
            (root/filename).write_text(src)
            return run(root,(['lean','-j1','-o',stem+'.olean',filename] if isL else
                             ['rocq','c','-q',filename]),bad=bad,env=env)
        for stem in (['BlindReview','ReviewBridge'] if isL else ['Capacity','Labels','BlindReview']):
            compile_file(stem,(source/(stem+'.'+suf)).read_text())
        original=(source/('SameB.'+suf)).read_text()
        compile_file('SameB',original)
        for name,a,b in [
                ('Ignore draw ID','both (eqN e f) (eqN x y)','both (eqN e e) (eqN x y)'),
                ('Let the right reviewer borrow the left budget','(timesN v (quotN','(timesN u (quotN'),
                ('Skip the right check','(eqN (Pack d z) raw)','(eqN raw raw)'),
                ('Erase the final local step','(CheckOffer e x raw d z) (eqN (nextName y) c)',
                 '(CheckOffer e x raw d z) (eqN c c)')]:
            assert original.count(a)==1
            msg=compile_file('Wrong',original.replace(a,b),True)
            if re.search('syntax error|unknown identifier|unexpected token|[Nn]ot found|[Uu]nknown module|cannot find',msg):
                raise RuntimeError(msg)
            line=(re.search(r'Wrong\.lean:(\d+):\d+: error',msg) if isL else
                  re.search(r'File ".*?Wrong.v", line (\d+),[^\n]*\nError',msg))
            if not line or int(line[1]) < 115:
                raise RuntimeError('Did not reach proof checking: '+msg[:300])
            out.append(label+' rejected the changed term in a proof at line '+line[1]+'. '+name+'.')
        return '\n'.join(out)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run Python without -O')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dual',action='store_true')
    p.add_argument('--mutate',action='store_true')
    args=p.parse_args()
    bodies()
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs=[pool.submit(lean,args.dual),pool.submit(rocq)]
        if args.mutate: jobs.extend(pool.submit(mutate,x) for x in [True,False])
        for task in jobs: print(task.result().strip(),flush=True)
    print('PASS')
