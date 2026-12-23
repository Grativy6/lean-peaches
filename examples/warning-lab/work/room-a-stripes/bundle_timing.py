"""Time the two polynomial checks on the same eight closed terms.
Run from the same Linux proof environment used by check_joint.py.
No measured duration participates in a proof.
"""
import json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path
from statistics import median
from check_joint import closure
from replay import HERE, ORIGINAL, RECEIPT, digest, require

OUT=RECEIPT.with_name('bundle-timing.json')
SOURCE=HERE/'BundleRows7.lean'


def run():
    inputs=closure('BundleCheck')
    data=SOURCE.read_text().split('def data1808 : List ℕ := [')[1].split(']')[0]
    examples=re.findall(r'0x[0-9a-f]+',data)[2:10]
    require(len(examples)==8,'example count')
    times={'Tree':[],'Bundle':[]}
    prefix='import BundleCheck\nopen Stripes\nset_option maxRecDepth 30000\nset_option maxHeartbeats 20000000\n'
    with tempfile.TemporaryDirectory(prefix='stripe-time-') as tmp:
        d=Path(tmp)
        env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ['LEAN_PATH'])
        shutil.copyfile(ORIGINAL/'lean-toolchain',d/'lean-toolchain')
        def job(*args,src=''):
            start=time.monotonic_ns()
            p=subprocess.run(['lean','-j2','-DwarningAsError=true','-DautoImplicit=false',*args],
                             env=env,cwd=d,timeout=150,capture_output=True,text=True,input=src)
            elapsed=time.monotonic_ns()-start
            require(not p.returncode and not p.stderr and not p.stdout,
                    (args,p.returncode,p.stdout[-500:],p.stderr[-500:]))
            return elapsed
        for module,f in inputs.items():
            shutil.copyfile(f,d/f.name)
            job('-o',module+'.olean',f.name)
        startup=job('--stdin',src=prefix)
        for method in ('Tree','Bundle','Bundle','Tree','Tree','Bundle'):
            body=''.join(f'example : {method}.valid {k} 0 0 (Bundle.decode 17 {word}).1 := by decide +kernel\n'
                         for k,word in enumerate(examples,1810))
            times[method].append(job('--stdin',src=prefix+body))
    return dict(scope='Eight identical covers, k=1810..1817. Fresh Lean process per trial, including import and decode. No elapsed threshold.',
                order=['Tree','Bundle','Bundle','Tree','Tree','Bundle'], import_ns=startup,
                elapsed_ns=times,median_ns={k:median(v) for k,v in times.items()},
                sha256={str(p.relative_to(HERE.parents[1])):digest(p) for p in
                        [*inputs.values(),SOURCE,Path(__file__)]})


if __name__=='__main__':
    result=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        old=json.loads(OUT.read_bytes())
        require(all(result[k]==old[k] for k in ('scope','order','sha256')),'changed inputs')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(result['elapsed_ns'],result['median_ns'])
