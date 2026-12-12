"""CLEAN PEACHES independent certificate. Use lake env python3 verify.py.
The optional --fresh instruction adds Lean's empty-kernel replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import os
import subprocess
import time

root=Path(__file__).resolve().parent
os.chdir(root)
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--fresh',action='store_true',help='also replay the imports and theorem in an empty Lean kernel')
flags=args.parse_args()
def verify_files():
    for line in Path('SHA256SUMS').read_text(encoding='utf-8').splitlines():
        sha,path=line.split('  ',1)
        if hashlib.sha256(Path(path).read_bytes()).hexdigest()!=sha:
            raise RuntimeError('Source checksum differs: '+path)
verify_files()
start=time.monotonic()
print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
deps=json.loads(Path('lake-manifest.json').read_text(encoding='utf-8'))['packages']
libs=[str((root/'.lake/packages'/e['name']/'.lake/build/lib/lean').resolve()) for e in deps]
libs=[p for p in libs if Path(p).is_dir()]
if not (root/'.lake/packages/mathlib/.lake/build/lib/lean').is_dir():
    raise RuntimeError('Need the pinned Mathlib package cache. See README.md.')
order=Path('ORDER.txt').read_text(encoding='utf-8').splitlines()
with TemporaryDirectory(dir=root/'.lake',prefix='independent-') as tmp:
    env={**os.environ,'LEAN_PATH':os.pathsep.join([tmp]+libs)}
    for i,item in enumerate(order,1):
        src=Path(item)
        dest=Path(tmp)/src.with_suffix('.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        cmd=['lean','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
             '-DwarningAsError=true','-o',str(dest),str(src)]
        print('%d/%d'%(i,len(order)),src,flush=True)
        subprocess.run(cmd,check=True,env=env)
    for client,mark in [('clients/CheckFiftyThree.lean','Verified 37 required paths and 48 blocks.'),
                        ('clients/CheckIndependent.lean','Verified 64 required paths and 48 blocks.')]:
        result=subprocess.run(['lean','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
            '-DwarningAsError=true',client],env=env,text=True,encoding='utf-8',stdout=subprocess.PIPE)
        print(result.stdout,flush=True)
        result.check_returncode()
        if mark not in result.stdout:raise RuntimeError('Missing client confirmation: '+client)
    print('Fresh source build and both consumers passed. Elapsed',round(time.monotonic()-start,2),flush=True)
    if flags.fresh:
        then=time.monotonic()
        print('Replaying clients.Independent and all its imports from an empty environment.',flush=True)
        subprocess.run(['leanchecker','--fresh','--verbose','clients.Independent'],env=env,check=True)
        print('Empty-kernel replay passed. Elapsed',round(time.monotonic()-then,2),flush=True)
verify_files()
print('Verified source hashes again. Elapsed',round(time.monotonic()-start,2),flush=True)
