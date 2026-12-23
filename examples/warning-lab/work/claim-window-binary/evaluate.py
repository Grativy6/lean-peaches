"""Repeat the two computations. The larger Lean evaluation can take several minutes."""
import argparse, os, shutil, subprocess, sys, tempfile, json
from pathlib import Path
import check
root=check.ROOT
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('--jumps-only',action='store_true',help='Only replay the 24 rows used to check the page')
args=cli.parse_args()
check.need(check.pins()==json.loads((root/'sources.json').read_bytes()),'Source pins')
with tempfile.TemporaryDirectory(prefix='whole-branches-eval-') as t:
    d=Path(t)
    shutil.copyfile(root/'lean-toolchain',d/'lean-toolchain')
    env=dict(os.environ,LEAN_PATH=t)
    def lean(m,emit=False):
        name=m+'.lean'
        shutil.copyfile(check.source(m),d/name)
        cmd=['lean','-j1','-DwarningAsError=true']
        if not emit:
            cmd+=['-o',m+'.olean']
            check.need(check.digest(d/name)==pins[name],name)
        p=subprocess.run(cmd+[name],env=env,cwd=d,capture_output=True,timeout=1200,check=True)
        check.need(not p.stderr and b'sorryAx' not in p.stdout,name)
        return p.stdout.decode().splitlines()
    pins=check.pins()
    for m in check.MODULES:
        if m=='Examples':break
        lean(m)
    check.need(lean('JumpRows',True)==(root/'jump-rows.txt').read_text().splitlines(),'Jump examples')
    print('PASS 24 jump rows computed directly by Lean',flush=True)
    if not args.jumps_only:
        rows=lean('Explore',True)
        check.need(rows==(root/'lean-examples.txt').read_text().splitlines(),'Larger examples')
        print('PASS 128 exact Lean output rows',flush=True)
        fp=d/'observed.txt'
        fp.write_text('\n'.join(rows)+'\n',encoding='utf8')
        subprocess.run([sys.executable,'-B',str(root/'crosscheck.py'),'--lean',str(fp)],cwd=d,check=True,timeout=900)
