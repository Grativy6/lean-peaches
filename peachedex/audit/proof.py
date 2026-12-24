"""Replay the seven target names against both readers using one temporary export."""
from pathlib import Path
import hashlib, subprocess, os, shutil, tempfile

HERE=Path(__file__).resolve().parent

def main():
    with tempfile.TemporaryDirectory(prefix='peachedex-handoffs-') as t:
        root=Path(t)
        env=dict(os.environ,LEAN_PATH='.')
        def get(*command):
            return subprocess.check_output(command,env=env,cwd=root,text=True,encoding='utf8')
        shutil.copyfile(HERE.parents[1]/'examples/free-to-open/Paths.lean',root/'Paths.lean')
        shutil.copyfile(HERE/'PageGap.lean',root/'PageGap.lean')
        names=[r.split()[-1] for r in (root/'PageGap.lean').read_text(encoding='utf8').splitlines() if r.startswith('#print axioms ')]
        if len(set(names))!=7:raise ValueError('inventory')
        output=get('lean','--version')
        if 'version 4.37.0-rc1,' not in output:raise ValueError(output)
        for name in ('Paths','PageGap'):
            output+=get('lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
        if 'sorryAx' in output:raise ValueError(output)
        export=root/'PageGap.export'
        with export.open('xb')as f:
            subprocess.run(['leanexport','PageGap','--',*names],env=env,cwd=root,stdout=f,check=True)
        def fingerprint():
            return hashlib.sha256(export.read_bytes()).hexdigest()+'  PageGap.export\n'
        before=fingerprint()
        output+=before+get('leanchecker','--from-export',export.name)
        for row in get('lean4lean','-v','--import',export.name).splitlines():
            if 'adding thmDecl Peach151.PageGap' in row:output+=row+'\n'
        output+=fingerprint()
        if before!=fingerprint() or any('adding thmDecl '+n+'\n' not in output for n in names):
            raise ValueError('different export or missing declaration')
        if output!=(HERE/'Verification.txt').read_text(encoding='utf8'):raise ValueError(output)
        print('PASS both readers, seven public targets, matching transcript and export digest')
if __name__=='__main__':main()
