"""Replay Three Reviewers with Python 3.10+, Lean, Rocq and rocqchk."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ['Triangle', 'Shape', 'Policy', 'Census']
LAWS = ['ClosureLaw', 'LosslessLaw', 'ExactLaw', 'FixedLaw', 'ObstructionLaw',
        'WitnessLaw', 'PolicyLaw', 'HiddenLaw']


def run(root, args, *, want_error=False):
    proc = subprocess.run(args, cwd=root, text=True, capture_output=True,
                          env=dict(os.environ, LEAN_PATH=str(root)))
    msg = proc.stdout + proc.stderr
    if want_error and proc.returncode and re.search(r'(?i)error[:( ]',msg):
        return msg
    if want_error or proc.returncode or re.search(r'(?i)\bwarning[: ]|admitted|sorryAx',msg):
        raise RuntimeError(f'{args} returned {proc.returncode}\n{msg[-2600:]}')
    return msg


def contract():
    data = (ROOT / 'common/Triangle.terms').read_bytes()
    chunks = re.split(rb'(?m)^@@ (\w+)\n', data)
    pairs = list(zip(chunks[1::2],chunks[2::2]))
    if chunks[0] or len(pairs) != 21 or len(dict(pairs)) != 21:
        raise ValueError('Malformed contract')
    for lang,ext,kw,suffix,ending in [('lean','lean',b'def',b'\n',' := by'),
                                     ('rocq','v',b'Definition',b'.\n','.')]:
        code = b'\n'.join((ROOT/lang/(mod+'.'+ext)).read_bytes() for mod in ['Triangle','Policy'])
        for key,body in pairs:
            heads = list(re.finditer(rb'(?m)^'+kw+b' '+key+rb' : [^\n]+ :=\n',code))
            if len(heads)!=1 or not code[heads[0].end():].startswith(body+suffix):
                raise ValueError(f'Mismatched term {key!r} in {lang}')
        for law in LAWS:
            name = re.sub(r'([a-z])([A-Z])',r'\1_\2', law).lower()
            decl = f'theorem {name} : {law}{ending}'
            if law.encode() not in dict(pairs) or decl not in code.decode().replace('Theorem','theorem').splitlines():
                raise ValueError(f'Check {name} in {lang}')
    print('Common bodies checked byte for byte in Lean and Rocq:',len(pairs))
    print('Contract SHA-256',sha256(data).hexdigest())
    print('Laws:',', '.join(LAWS),flush=True)


def rocq():
    output = [run(ROOT, ['rocq','--version']).strip()]
    with TemporaryDirectory() as tmp:
        wd=Path(tmp)
        names=[]
        for m in MODULES:
            source = ROOT/'rocq'/(m+'.v')
            code = source.read_text()
            if re.search(r'\b(?:Axioms?|Admit|Admitted|admit|Parameter|Parameters|Unsafe|Abort|native_compute)\b', code):
                raise ValueError(source)
            shutil.copyfile(source, wd/source.name)
            output.append(source.name+' SHA-256 '+sha256(source.read_bytes()).hexdigest())
            run(wd,['rocq','c','-q',source.name])
            local = re.findall(r'(?m)^(?:Lemma|Theorem|Example|Corollary|Fact) +(\w+)', code)
            if not local:
                raise ValueError(m)
            names += [m+'.'+name for name in local]
        if len(names) != len(set(names)):
            raise ValueError('Duplicate names')
        a = 'Require '+' '.join(MODULES)+'.\n'+''.join('Print Assumptions '+nm+'.\n' for nm in names)
        (wd/'Assumptions.v').write_text(a)
        log = run(wd,['rocq','c','-q','Assumptions.v'])
        if log.count('Closed under the global context') != len(names) or 'Axioms:' in log:
            raise RuntimeError(log)
        output.append('All '+str(len(names))+' Rocq results closed under the global context.')
        output.extend(names)
        run(wd,['rocqchk','-silent',*MODULES])
        output.append('rocqchk accepted all four modules with dependencies.')
    return '\n'.join(output)


def negative(lang):
    # Mutate a single well-typed term. Require failure in the proof section.
    lean = lang=='lean'
    ext = 'lean' if lean else 'v'
    file = 'Triangle.'+ext
    initial=(ROOT/lang/file).read_text()
    proofs=initial.index(('theorem' if lean else 'Theorem')+' closure_law')
    start=initial[:proofs].count('\n')+1
    rows=[]
    with TemporaryDirectory() as tmp:
        wd=Path(tmp)
        if lean:
            shutil.copyfile(ROOT/'lean/lean-toolchain',wd/'lean-toolchain')
        for meaning,old,new in [
            ('forget B agreement','MatchAt D p q) (both','MatchAt D q r) (both'),
            ('reverse CA','Path D p q a c) (r c a)','Path D p q a c) (r a c)'),
            ('allow a different start','(h (g (f a))) a','(h (g (f a))) (f a)'),
            ('swap odd for even','(addBit (addBit u v) w) oneBit','(addBit (addBit u v) w) (flipBit oneBit)'),
            ('replace different by same','(Graph Bit flipBit)','(Graph Bit stay)')]:
            if initial[:proofs].count(old)!=(2 if meaning=='replace different by same' else 1):
                raise ValueError(old)
            (wd/file).write_text(initial[:proofs].replace(old,new)+initial[proofs:])
            m = run(wd,['lean',file] if lean else ['rocq','c','-q',file],want_error=True)
            pat = r'Triangle\.lean:(\d+):' if lean else r'Triangle\.v", line (\d+)'
            match=re.search(pat,m)
            if not match or int(match[1]) < start:
                raise RuntimeError('Unexpected failure site.\n'+m[:1200])
            rows.append(f'{lang} rejected edit in proof section at line {match[1]}: {meaning}')
    return '\n'.join(rows)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dual', action='store_true', help='also run leanexport, leanchecker and lean4lean')
    ap.add_argument('--mutate', action='store_true', help='try five broken claims in each prover')
    opt=ap.parse_args()
    contract()
    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs=[pool.submit(rocq),pool.submit(run,ROOT,[sys.executable,'-B','lean/verify.py']+
                                                      (['--dual'] if opt.dual else []))]
        if opt.mutate:
            jobs += [pool.submit(negative,l) for l in ['lean','rocq']]
        for job in jobs:
            print(job.result().strip(),flush=True)
    print(run(ROOT,[sys.executable,'-B','examples.py']).strip(),flush=True)
    print('PASS')
