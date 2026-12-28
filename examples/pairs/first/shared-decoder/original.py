"""Replay OneEdge unchanged under Lean 4.34.1 and check the two port spellings."""
from hashlib import sha256
import json, os, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
CACHE=Path.home()/'.cache'
DEFAULT=CACHE/'hearthline-rh-20261127-3s9rdtk0/elan/toolchains/leanprover--lean4---v4.34.1/bin/lean'
OLD=Path(os.environ.get('GEN1_EDGE_LEAN',DEFAULT)).expanduser().resolve()
MATH=Path(os.environ.get('GEN1_EDGE_MATHLIB',CACHE/'hearthline-mathlib-d13f23b723')).expanduser().resolve()
ORDER=[
  "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination",
  "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching",
  "OneEdge/Colors",
  "OneEdge/Rows",
  "OneEdge/Graph",
  "OneEdge/Geometry",
  "OneEdge/Spine",
  "OneEdge/Counts",
  "OneEdge/Domination",
  "OneEdge/Neighborhood",
  "OneEdge/Closed",
  "OneEdge/Matching",
  "OneEdge/Induced",
  "OneEdge/Result",
  "OneEdge/Flips",
  "OneEdge/Observers",
  "OneEdge/Broadcast",
  "OneEdge/Branches",
  "OneEdge/Hidden",
  "OneEdge/Cost",
  "OneEdge/AllBits",
  "OneEdge/Fixed",
  "OneEdge/Seven",
  "OneEdge/Bridge"
]
ALT={'OneEdge/Rows','OneEdge/Seven'}


def require(ok,why):
    if not ok:
        raise RuntimeError(why)


def main():
    require(OLD.is_file() and OLD.with_name('leanchecker').is_file(),
            'GEN1_EDGE_LEAN must name the Lean 4.34.1 executable beside leanchecker')
    require(MATH.is_dir(),'GEN1_EDGE_MATHLIB must point to a compiled Mathlib d13f23b723 checkout')
    pins=json.loads((HERE/'pins.json').read_bytes())
    def checked(rel):
        data=(HERE/rel).read_bytes()
        require(sha256(data).hexdigest()==pins[rel]['sha256'],rel)
        return data
    meta=json.loads(checked('lean/original-check/mathlib.json'))
    require(meta['rev']=='d13f23b723b8a846827a245b89c10fc7d3f11612','Mathlib version')
    for rel,h in meta['inputs'].items():
        require(sha256((MATH/rel).read_bytes()).hexdigest()==h,'Original Mathlib mismatch '+rel)
    print('Mathlib',meta['rev'],'matches toolchain, manifest and all 13 direct imports.')
    with TemporaryDirectory(prefix='edge34-') as home:
        d=Path(home)
        libs=[d,MATH/'.lake/build/lib/lean',*sorted(MATH.glob('.lake/packages/*/.lake/build/lib/lean'))]
        env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_SYSROOT=str(OLD.parent.parent),
            PATH=str(OLD.parent)+os.pathsep+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,libs)))
        def call(exe,*args):
            p=subprocess.run([str(exe),*args],env=env,cwd=d,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,text=True,timeout=240)
            require(p.returncode==0 and 'sorryAx' not in p.stdout and 'warning:' not in p.stdout,
                    (args,p.stdout[-1600:]))
            return p.stdout
        version=call(OLD,'--version').strip()
        require('version 4.34.1,' in version,version)
        print(version)
        for m in ORDER:
            body=checked('lean/pinned/'+m+'.lean')
            if m in ALT:
                original=checked('lean/original-check/'+m+'.lean')
                require(original.count(b'| h n ih =>')==1 and
                        original.replace(b'| h n ih =>',b'| ind n ih =>')==body,m)
                body=original
                print('Verified sole newer change h to ind in',m)
            p=d/(m+'.lean')
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(body)
            call(OLD,'-j2','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
        audit=checked('lean/original-check/Audit.lean')
        require(audit.count(b'#guard_msgs in')==78 and audit.count(b'#print axioms ')==78,'Audit size')
        (d/'Audit.lean').write_bytes(audit)
        call(OLD,'-j2','-DwarningAsError=true','Audit.lean')
        out=call(OLD.with_name('leanchecker'),'-v','OneEdge')
        expected={'replaying '+m.replace('/','.') for m in ORDER if m.startswith('OneEdge/')}
        require(len(expected)==22 and expected<=set(out.splitlines()),out[-1200:])
        print('PASS original graph chapter. 22 original modules, two imports, 78 guarded axiom checks and leanchecker.')


if __name__=='__main__':
    main()
