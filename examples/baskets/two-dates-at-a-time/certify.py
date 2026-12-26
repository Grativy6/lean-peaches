"""Check one proposed pair schedule locally. A saved kit never supplies code to run."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory
from check import build,encode
from crosscheck import certify,render
from verify import ROOT,LEAN,ROCQ,OLD,EXTRA,PINS,run,digest,common,require

def schedule(line):
    words=line.split()
    require(words and re.fullmatch('[1-9][0-9]?',words[0]),'Give the number of dates first.')
    t=int(words[0])
    require(2<=t<=64 and len(words)<=4097,'Expected 2 to 64 dates and at most 4096 pairs.')
    edges=[]
    for pair in words[1:]:
        require(re.fullmatch('[1-9][0-9]?-[1-9][0-9]?',pair),'Use date pairs like 1-3.')
        a,b=map(int,pair.split('-'))
        require(max(a,b)<=t,'Date outside the stated schedule.')
        edges.append((a-1,b-1))
    return t,edges

def generate(line,exes):
    t,edges=schedule(line)
    case=certify(exes,[(t,edges)])[0]
    _,_,kind,word,kept=case
    # Bind the packet to the input order, including repeated slots.
    links=[list((a+1,b+1)) for a,b in edges]
    ls=render([case],True).replace('private def ','def ').replace('example (n :','theorem scheduleReceipt (n :')
    rs=render([case],False).replace('Example receipt_0 ','Theorem scheduleReceipt ')
    files={'Schedule.lean':ls.encode(),'Schedule.v':rs.encode()}
    base=['verify.py','check.py','crosscheck.py','certify.py','rust/calendar.rs']
    for folder in ['common','lean','rocq']:
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'calendar-review/1','request':encode(t,edges),'dates':t,'comparisons':links,
          'scope':'Every admitted history on every input, fixed exception, ring size at least three.',
          'result':kind,'meaning':('Pair checks suffice if they all pass across the admitted rule.'
          if kind=='linked' else 'There is an admitted rule passing those checks and failing full observation.'),
          'limits':'This certifies the schedule only. No actual sender or admission list was tested.',
          'tree_slots':[k+1 for k in kept] if kind=='linked' else None,
          'separating_word':word if kind=='split' else None,
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['schedule.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
    return files

def compare(folder,files):
    for name,b in files.items():
        require((folder/name).read_bytes()==b,'Different request, proof or kit at '+name)

def export(folder,files):
    folder.mkdir(exist_ok=False)
    for name,b in files.items():
        with (folder/name).open('xb') as out:out.write(b)

def prepare(d):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    require('4.37.0-rc1' in run(d,'lean','--version'),'Lean version')
    for name in [*PINS,LEAN.stem]:
        p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
        if name in PINS:require(digest(p)==PINS[name],name)
        shutil.copyfile(p,d/p.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
    for p in (OLD,*(ROOT/'rocq/pinned'/(k+'.v') for k in EXTRA),ROCQ):
        shutil.copyfile(p,d/p.name)
        run(d,'rocq','c','-q',p.name)

def replay(d,files):
    # Always compile freshly constructed proof terms, even during a comparison.
    for name in ('Schedule.lean','Schedule.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Schedule.olean','Schedule.lean')
    (d/'Detail.lean').write_text('import Schedule\n#print axioms scheduleReceipt\n')
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    a=re.fullmatch(r"'scheduleReceipt' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",report)
    require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),report)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Schedule','--','scheduleReceipt',stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    require('adding thmDecl scheduleReceipt' in out and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Schedule.v')
    (d/'Detail.v').write_text('Require Schedule.\nPrint Assumptions Schedule.scheduleReceipt.\n')
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==1 and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Schedule')
    print('PASS Rocq receipt and dependency check',digest(d/'Schedule.v'),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dates',help='for example "4 1-2 2-3 3-4"')
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--save',type=Path,help='Write both proofs and the manifest to a new folder')
    group.add_argument('--compare',type=Path,help='Compare an existing receipt with a separate schedule')
    args=parser.parse_args()
    schedule(args.dates)
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files=generate(args.dates,[build(d,opt) for opt in (0,3)])
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files)
        if args.save:export(args.save,files)
        if args.compare:print('PASS both proof sources and manifest match this separate request.')
    receipt=json.loads(files['schedule.json'])
    print(receipt['request'])
    print(receipt['result'].upper(),receipt['meaning'])
    print(receipt['limits'])
    if receipt['separating_word']:print('Witness word',receipt['separating_word'],'and its complement.')
    else:print('Keep comparison slots',*receipt['tree_slots'])

if __name__=='__main__':
    main()
