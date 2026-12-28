"""Replay the original finite bounds with both independent implementations.
Keep the published files byte-for-byte. Restore the original relative paths
only in a temporary directory. Run with Python 3.11+, from a POSIX filesystem.
"""
from pathlib import Path
from hashlib import sha256
import json,subprocess,sys,shutil
from tempfile import TemporaryDirectory

base=Path(__file__).resolve().parent
stems=('band_check','band_verify','half_search','half_extra','half_verify','half_seven')


def require(p,s):
    if not p:
        raise ValueError(s)


def replay():
    manifest=json.loads((base/'files.json').read_bytes())
    with TemporaryDirectory(prefix='stripe-replay-') as tmp:
        tmp=Path(tmp)
        archive=tmp/'receipt-archives'/'2026-12-22-room-a-stripes'
        scripts=tmp/'work'/'room-a-stripes'
        archive.mkdir(parents=True)
        scripts.mkdir(parents=True)
        for f,h in sorted(manifest.items()):
            src=base/f
            require(src.parent==base and sha256(src.read_bytes()).hexdigest()==h,f)
            shutil.copyfile(src,(scripts if f.endswith('.py') else archive)/f)
        for stem in stems:
            p=subprocess.run([sys.executable,'-B',stem+'.py'],cwd=scripts,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
            require(p.returncode==0,(stem,p.stdout.decode(errors='replace')[-900:]))
            print('Matched published arithmetic',stem,flush=True)
    narrow,wide=(json.loads((base/(s+'-verified.json')).read_bytes()) for s in ['band','half'])
    print('First band',narrow['tuples'],'tuples',narrow['soluble'],'soluble',narrow['small'],
          'short offsets',len(narrow['addresses']),'whole addresses',narrow['unmetBits'],'bits short')
    print('Half range',wide['tuples'],'tuples',wide['soluble'],'soluble',wide['short'],
          'short offsets',wide['whole'],'whole addresses',wide['stillPossibleAfterE'],'successive survivors')
    print('The independent checks stop at 511. The last block example at 1045 is a separate control.')


if __name__=='__main__':
    replay()
