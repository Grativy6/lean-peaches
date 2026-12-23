"""Verify the two LaneAudit receipts, or replay the full proof with --fresh.

The initial clean run timed out during lean4lean. Both reader receipts
refer to the exact same export. No timeout is imposed on a fresh replay.
"""
import json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from check_combined import read_axioms
from check_joint import closure
from replay import HERE, ORIGINAL, RECEIPT, digest, require

ROOT=RECEIPT.parent
FIRST=ROOT/'lane-first.json'
SECOND=ROOT/'lane-second.json'
BOTH=ROOT/'LaneAudit.json'
PROOF=ROOT/'held-seventeen.ndjson'


def inputs():
    report=json.loads(FIRST.read_bytes())
    sources=closure('LaneAudit')
    require({p.name:digest(p) for p in sources.values()}==report['sources'],'source mismatch')
    for k,v in report['pins'].items():
        require(digest(HERE.parent/k/'pins.json')==v,'pin mismatch')
    for f,h in report['runners'].items():
        require(digest(HERE/f)==h,'runner changed')
    names=re.findall(r'^#print axioms ([\w.]+)$',sources['LaneAudit'].read_text(),re.M)
    require(len(names)==len(set(names))==82 and names==report['targets']==list(report['axioms']),'target list')
    require(all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in report['axioms'].values()),'axioms')
    require(report['readers']==['Lean default kernel accepts the solution'],'first reader')
    return report,sources


def assemble(first):
    second=json.loads(SECOND.read_bytes())
    require((second['proof'],second['size'])==(first['export'],first['export_bytes']),'different proof')
    require(second['targets']==first['targets'] and set(second['found'])==set(first['targets']),'second inventory')
    require(second['exit']==0 and re.fullmatch(r'checked \d+ declarations',second['result']),'second reader')
    return dict(first,readers=first['readers']+[second['result']],
                resumed='The first lean4lean process timed out. A new process read the retained export without a time limit.',
                evidence={p.name:digest(p) for p in (FIRST,SECOND)},
                runners={**first['runners'],Path(__file__).name:digest(Path(__file__))})


def fresh(first,sources):
    with tempfile.TemporaryDirectory(prefix='seventeen-') as scratch:
        d=Path(scratch)
        env=dict(os.environ,LEAN_PATH=scratch+os.pathsep+os.environ['LEAN_PATH'])
        shutil.copyfile(ORIGINAL/'lean-toolchain',d/'lean-toolchain')
        def run(*args):
            p=subprocess.run(args,cwd=d,env=env,stdin=subprocess.DEVNULL,capture_output=True,text=True)
            require(p.returncode==0 and not p.stderr and 'sorryAx' not in p.stdout,
                    (args[:3],p.returncode,p.stdout[-600:],p.stderr[-600:]))
            return p.stdout
        require(run('lean','--version').strip()==first['lean'],'toolchain changed')
        for mod,src in sources.items():
            shutil.copyfile(src,d/src.name)
            require(digest(d/src.name)==first['sources'][src.name],'copy')
            flags=['-DautoImplicit=false'] if src.parent==HERE else []
            lines=run('lean','-j2','-DwarningAsError=true',*flags,'-o',mod+'.olean',src.name)
        names=first['targets']
        require(read_axioms(names,lines)==first['axioms'],'axiom report')
        path=d/'seventeen.ndjson'
        with path.open('xb') as out:
            subprocess.run(['leanexport','LaneAudit','--',*names],cwd=d,env=env,check=True,stdout=out)
        before=digest(path)
        print('Fresh export',before,'matches recorded bytes',before==first['export'],flush=True)
        require(run('leanchecker','--from-export',path.name).strip()==first['readers'][0],'first reader')
        log=run('lean4lean','-v','--import',path.name).splitlines()
        loaded={l.split('adding thmDecl ',1)[1].split()[0] for l in log if 'adding thmDecl ' in l}
        require(set(names)<=loaded and re.fullmatch(r'checked \d+ declarations',log[-1]),'second reader')
        require(before==digest(path),'changed export')
        print(log[-1])


if __name__=='__main__':
    record,paths=inputs()
    args=sys.argv[1:]
    if args==['--fresh']:
        fresh(record,paths)
    elif args==['--inputs']:
        require(PROOF.stat().st_size==record['export_bytes'] and digest(PROOF)==record['export'],'retained proof')
    else:
        require(args in ([],['--assemble']),'usage')
        report=assemble(record)
        if args:
            require(PROOF.stat().st_size==record['export_bytes'] and digest(PROOF)==record['export'],'retained proof')
            with BOTH.open('x') as out:
                out.write(json.dumps(report,indent=2)+'\n')
        require(json.loads(BOTH.read_bytes())==report,'combined report mismatch')
        print(report['readers'])
    print(len(paths),'source files,',len(record['targets']),'targets, recorded hash',record['export'])
