"""A complete trigger checklist using five partial tables. No candidate file is modified."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil
from certify import ROOT,request,trial,programs,prepare,replay,sources,common,require
from verify import run,digest

CONTROL=[
  ('only-two','usable',5,2),
  ('six','usable',5,7),
  ('only-nine','usable',4,9),
  ('ordinary-seven','advertised',2,7),
  ('ordinary-nine','advertised',3,9)
]

def cases(progs):
    rows=[]
    for name,mode,k,z in CONTROL:
        path=ROOT/(name+'.tsv')
        line=request(path.read_bytes(),str(k),mode)
        row=trial(progs,line)
        require(row['absent']==sorted([6,z]),(name,row['absent']))
        rows.append(row)
        print('PASS only absent reachable code',mode,z,line,digest(path),flush=True)
    return rows

def proof(d):
    import verify as contract
    files=[ROOT/'keys'/('Keys.'+ext) for ext in ('lean','v')]
    prev=contract.ROOT
    try:
        contract.ROOT=ROOT/'keys'
        contract.terms(*files,3,1)
    finally:contract.ROOT=prev
    for f in files:
        text=f.read_text(encoding='utf8')
        require(not re.search(r'\b(sorry|admit|axiom|admitted|parameter|unsafe|native_decide|abort|native_compute|extern)\b',text,re.I),f.name)
        shutil.copyfile(f,d/f.name)
    run(d,'lean','-DwarningAsError=true','-j2','-o','Keys.olean','Keys.lean')
    (d/'KeyAudit.lean').write_text('import Keys\n#print axioms key_law\n')
    ax=run(d,'lean','-j2','-DwarningAsError=true','KeyAudit.lean').strip()
    m=re.fullmatch(r"'key_law' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",ax)
    require(m and (not m[1] or set(m[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),ax)
    print(ax)
    nd=d/'Key.ndjson'
    with nd.open('xb') as f:run(d,'leanexport','Keys','--','key_law',stream=f)
    sha=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean core')
    out=run(d,'lean4lean','-v','--import',str(nd))
    names={l.split('adding thmDecl ',1)[1].split()[0] for l in out.splitlines() if 'adding thmDecl ' in l}
    require('key_law' in names and sha==digest(nd),'Lean replay')
    print('PASS both Lean readers for key_law',sha,flush=True)
    run(d,'rocq','c','-q','Keys.v')
    (d/'KeyAudit.v').write_text('Require Keys.\nPrint Assumptions Keys.key_law.\n')
    report=run(d,'rocq','c','-q','KeyAudit.v')
    require('Closed under the global context' in report and 'Axioms:' not in report,report)
    run(d,'rocqchk','-silent','Keys')
    print('PASS Rocq key_law and dependencies',digest(d/'Keys.v'),flush=True)
    for src in files:
        lean=src.suffix=='.lean'
        text=src.read_text()
        boundary=text[:text.index('theorem key_law' if lean else 'Theorem key_law')].count('\n')+1
        cmd=['lean','-j2'] if lean else ['rocq','c','-q']
        for old,new in [('ask Seven','ask six'),('ask Nine','ask Seven'),('ask two','ask three')]:
            require(text.count(old)==1,old)
            p=d/('Wrong'+src.suffix)
            p.write_text(text.replace(old,new),encoding='utf8')
            err=run(d,*cmd,p.name,error=True)
            where=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',err)
            require(where and int(where[1])>=boundary and
                not re.search(r'unknown identifier|syntax|timeout|not found|heartbeats|unexpected token',err,re.I),err[:520])
            print('REJECT',old,'->',new,src.suffix,'line',where[1])

if __name__=='__main__':
    common()
    with TemporaryDirectory() as temp:
        d=Path(temp)
        rows=cases(programs(d))
        files=sources(rows)
        for name,b in files.items():require((ROOT/'examples/probes'/name).read_bytes()==b,'changed table')
        prepare(d)
        replay(d,files,rows)
        proof(d)
        print('PASS 5 isolation tables and the characterization of every sufficient positive probe set.')
