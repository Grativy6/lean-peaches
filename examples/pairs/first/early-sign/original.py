"""Run the Gen 1 audit unchanged with the original qualified module path."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,subprocess

HERE=Path(__file__).resolve().parent


def main():
    pins=json.loads((HERE/'pins.json').read_bytes())
    def checked(rel):
        b=(HERE/rel).read_bytes()
        if sha256(b).hexdigest()!=pins[rel]['sha256']:
            raise RuntimeError(rel)
        return b
    with TemporaryDirectory(prefix='sign-audit-') as temp:
        root=Path(temp)
        m=root/'examples/spectral/Contact.lean'
        m.parent.mkdir(parents=True)
        m.write_bytes(checked('lean/pinned/Contact.lean'))
        (root/'Audit.lean').write_bytes(checked('lean/original-check/Audit.lean'))
        env=dict(os.environ,LEAN_PATH=str(root)+os.pathsep+os.environ['LEAN_PATH'])
        def run(*args):
            out=subprocess.run(args,cwd=root,env=env,check=True,text=True,timeout=240,
                               stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout
            if 'warning:' in out or 'sorryAx' in out:
                raise ValueError(out[-500:])
            return out
        run('lean','-j2','-DwarningAsError=true','-o','examples/spectral/Contact.olean',
            'examples/spectral/Contact.lean')
        out=run('lean','-j2','-DwarningAsError=true','Audit.lean')
        if '11 named results checked.' not in out or out.count('Peaches.Contact.')!=11:
            raise RuntimeError(out[-900:])
        print(out.strip())
        run('leanchecker','examples.spectral.Contact')
        print('PASS original spectral algebra, 11 named results and Lean replay')


if __name__=='__main__':
    main()
