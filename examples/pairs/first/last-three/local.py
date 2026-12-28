"""First part of the k=4,6,8 exclusion. Only the local direction is checked here."""
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
import sys
import extract

ROOT=Path(__file__).resolve().parent
NAMES=['LiftBits','WordRows','Reconstruction','Readings53','Generators53','Decode53',
       'TagChecks','LocalSamples','MoveSamples','LiftRoots','SeedCheck','LocalExclusion','AtLimits']
TARGETS=['LiftBits.compare_tags','WordRows.faithful','Reconstruction.straight','Reconstruction.corner',
         'Decode53.decode4','Decode53.decode6','Decode53.decode8',
         'MoveSamples.transfer4','MoveSamples.transfer6','MoveSamples.transfer8','LiftRoots.lift',
         'SeedCheck.pick','LocalExclusion.unique4','LocalExclusion.unique6','LocalExclusion.unique8',
         'AtLimits.four','AtLimits.six','AtLimits.eight']


def require(ok,detail):
    if not ok:raise ValueError(detail)


def run(d,*cmd,bad=None):
    r=subprocess.run(cmd,cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
    msg=r.stdout.decode(errors='replace')
    if bad is None:
        require(r.returncode==0 and not re.search('Warning:|Error:',msg),(cmd,msg[-800:]))
    else:
        require(r.returncode and 'Error:' in msg and 'Warning:' not in msg,(cmd,msg[-500:]))
        err=re.search(r'File ".*?\.v", line (\d+),',msg)
        require(err,bad)
        lines=(d/cmd[-1]).read_text().splitlines()
        n=int(err[1])
        head='\n'.join(lines[:n])
        require('Proof.' in head[head.rindex(bad):] and 'Qed.' not in '\n'.join(lines[:n-1])[head.rindex(bad):],(bad,n))
    return msg


def verify():
    extract.verify()
    frozen=json.loads((ROOT/'local.json').read_bytes())
    print(run(ROOT,'rocq','--version').strip(),flush=True)
    with TemporaryDirectory(prefix='local-limits-') as scratch:
        d=Path(scratch)
        for m in frozen['inherited']+NAMES:
            path=ROOT/'rocq/pinned'/(m+'.v')
            source=path.read_bytes()
            require(hashlib.sha256(source).hexdigest()==frozen['hashes'][m],m)
            require(not re.search(rb'\b(?:Axioms?|Admitted|Admit|admit|Parameters?|Unsafe|Abort|native_compute)\b',source),m)
            (d/path.name).write_bytes(source)
            run(d,'rocq','c','-q',path.name)
            if m in ('NineLimits','Decode53','LocalSamples','AtLimits'):print('Built through',m,flush=True)
        audit='Require AtLimits.\n'+''.join('Print Assumptions '+x+'.\n' for x in TARGETS)
        (d/'Audit.v').write_text(audit)
        msg=run(d,'rocq','c','-q','Audit.v')
        require(msg.strip().splitlines()==['Closed under the global context']*len(TARGETS),msg)
        print('PASS',len(TARGETS),'closed Rocq targets.',flush=True)
        log=run(d,'rocqchk','-bytecode-compiler','yes','-m','AtLimits')
        require('Modules were successfully checked' in log,log[-400:])
        for x in TARGETS:require('checking cst:'+x in log,x)
        print('PASS recursive Rocq check',*TARGETS,flush=True)
        for old,new,name in [('test 6 3 11 1024','test 6 3 11 1023','census4'),
            ('test 9 5 11 1024','test 9 5 11 1023','census6'),
            ('fixedScore i k j - diag 4','fixedScore i k j - diag 3','bases')]:
            s=(d/'Decode53.v').read_text()
            require(s.count(old)==1,old)
            (d/'Changed.v').write_text(s.replace(old,new))
            run(d,'rocq','c','-q','Changed.v',bad='Lemma '+name+' ')
            print('REJECT altered diagonal inside',name,flush=True)
        print('Local separation holds without an exponent ceiling. The existence of a collision is a separate question.')


if __name__=='__main__':
    verify()
