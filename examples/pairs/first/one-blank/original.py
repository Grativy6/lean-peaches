"""Replay the complete Gen 1 input files, unchanged, on Lean 4.24.0."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess
import os
import json

HERE=Path(__file__).resolve().parent
OLD=Path(os.environ.get("GEN1_ORIGINAL_LEAN","")).resolve()


def main():
    if not OLD.is_file():
        raise SystemExit('Set GEN1_ORIGINAL_LEAN to the installed Lean 4.24.0 binary.')
    pins=json.loads((HERE/"pins.json").read_bytes())
    with TemporaryDirectory() as t:
        d=Path(t)
        env=dict(os.environ,PATH=str(OLD.parent)+os.pathsep+os.environ['PATH'],
                 LEAN_PATH=t,LEAN_SYSROOT=str(OLD.parent.parent))
        def call(*args):
            p=subprocess.run([str(OLD),*args],cwd=t,env=env,timeout=210,text=True,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode or 'sorryAx' in p.stdout:
                raise RuntimeError(p.stdout[-1500:])
            return p.stdout
        version=call('--version')
        if 'version 4.24.0,' not in version:
            raise ValueError(version)
        print(version.strip())
        for name in ['EarnedShelf','WhoGoesFirst','OneBlank']:
            f=('lean/' if name=='OneBlank' else 'lean/pinned/')+name+'.lean'
            data=(HERE/f).read_bytes()
            if name!='OneBlank' and sha256(data).hexdigest()!=pins[f]['sha256']:
                raise ValueError(f)
            (d/(name+'.lean')).write_bytes(data)
            call('-s65536','-j2','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
        result=call('-s65536','-j2','-DwarningAsError=true','--run',str(HERE/'lean/original-check/Audit.lean'))
        for name in ['EarnedShelf.Gremlin.best_no_iff','WhoGoesFirst.Layers.exact_range','OneBlank.window_law','OneBlank.joined_law']:
            if ('PASS '+name+' ') not in result:
                raise ValueError('Missing replay result '+name)
        for line in result.splitlines():
            if not line.startswith('PASS ') or line.startswith(('PASS EarnedShelf.Gremlin.best_no_iff ',
                    'PASS WhoGoesFirst.Layers.exact_range ','PASS OneBlank.window_law ','PASS OneBlank.joined_law ')):
                print(line)
        print("PASS complete original files and extension, safe declaration replay.")


if __name__=='__main__':
    main()
