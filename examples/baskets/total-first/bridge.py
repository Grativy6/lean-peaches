"""Replay the 23-case proof through TwoMore, LedgerNumber and TotalFirst."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil,re
from certify import generate,compare
from verify import common,require,run,digest,ROOT
from crosscheck import prepare,programs

PINS={
    "all.csv": "ff88ef956d76178db3600c4c925fe3d3f1d50450b02c8c135c45879db240405c",
    "LedgerNumber.lean": "fdc13ff585605a178d07486fa6e05a8bf8927865bb151677d75d33f9731490f3",
    "LedgerNumber.terms": "90902e3de4a945444bb5dc2d86e7c401c526210c62b6ce34291ea41936ceb484",
    "LedgerNumber.v": "730e60a5378caa0e39815b48833c80c9574da4b66ba3c98b75696ebf2d6f0286",
    "six.csv": "1cf96e2f3fdef02d30259a1ad802f4db3a769300a7775ae4546c343d4fde111a",
    "TwoMore.lean": "8e2587a9d15a75ff3600ebb9b08426d5fae18e56e1148a890c2f4de6431d40c5",
    "TwoMore.terms": "fc40a01fad7556ea94440b75a0a85a4a9084513787546e9a026c4f65a7c499ad",
    "TwoMore.v": "6cb4f46cd73fc1c8c73314ec644d5cd43c59c9ef3085eb180255a89f79957122"
}

def check(d):
    source=ROOT/'link'
    for name,h in PINS.items():
        require(digest(source/name)==h,'Changed earlier source '+name)
        print(name,h)
    for name,page,k in [('all',29,'*'),('six',9,'6')]:
        raw=(source/(name+'.csv')).read_text().splitlines()
        require(raw==['old,7,2,6,2,6','new,1,4,6,3,4,4,1','total,'+k,'page,'+str(page)],name)
    files,rows=generate((ROOT/'desk.csv').read_bytes(),programs(d))
    compare(ROOT/'examples/desk',files)
    require(rows[0]['packet']=='001001' and rows[0]['trace'][2]=='total 2 2','Wrong packet')
    for name in ['TwoMore','LedgerNumber','Ticket']:
        for ext in ['v','lean']:
            file=name+'.'+ext
            if name=='Ticket':(d/file).write_bytes(files['Tables.'+ext])
            else:shutil.copyfile(source/file,d/file)
        run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
        run(d,'rocq','c','-q',name+'.v')
    terms=(source/'Handoff54.terms').read_text()
    parts=re.split('^@@ (\\w+)\\n',terms,flags=re.M)
    require(len(parts)==9 and not parts[0],'Bridge terms')
    paired={}
    names=['desk_ledger','desk_index','desk_stop']
    for ext in ['lean','v']:
        code=(source/('Handoff54.'+ext)).read_text()
        kind='def' if ext=='lean' else 'Definition'
        for id,body in zip(parts[1::2],parts[2::2]):
            require(code.count(kind+' '+id+' : Prop :=\n'+body)==1,'Missing statement '+id)
        require(re.findall(r'^(?:theorem|Theorem) (\w+)',code,re.M)==names,'Bridge inventory')
        require(not re.search(r'\b(axiom|Axiom|admit|Admitted|sorry|unsafe|native_decide|Abort|Parameter)\b',code),'Untrusted declaration')
        paired['Tables.'+ext]=code.encode()
        print(ext,digest(source/('Handoff54.'+ext)))
    replay_link(d,paired,names)
    for ext,cmd in [('lean',['lean','-j2','-DwarningAsError=true']),('v',['rocq','c','-q'])]:
        code=paired['Tables.'+ext].decode()
        for fragment,rewrite in [('zero) 29)','zero) 28)'),('three) 9))','three) 8))'),
                                 ('(TotalFirst.Word widths0 codes0 two 9) 9','(TotalFirst.Word widths0 codes0 two 9) 8'),
                                 ('(TotalFirst.minus six (widths0 two)) two','(TotalFirst.minus six (widths0 two)) one')]:
            require(fragment in code,'mutation')
            name='Wrong.'+ext
            (d/name).write_text(code.replace(fragment,rewrite,1))
            msg=run(d,*cmd,name,error=True)
            pos=re.search(r'Wrong\.lean:(\d+):' if ext=='lean' else r'Wrong\.v", line (\d+),',msg)
            first=next(i for i,line in enumerate(code.splitlines(),1) if 'theorem desk_index' in line.lower())
            require(pos and int(pos[1])>first and
                    not re.search('timeout|syntax error|unknown identifier|not found|heartbeats',msg,re.I),msg[:500])
            print('REJECT',ext,rewrite,'in proof at',pos[1])

def replay_link(d,files,names):
    for name in ('Tables.lean','Tables.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Tables.olean','Tables.lean')
    (d/'Detail.lean').write_text('import Tables\n'+''.join('#print axioms '+k+'\n' for k in names))
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    lines=report.splitlines()
    require(len(lines)==len(names),'Lean claim count')
    for name,v in zip(names,lines):
        a=re.fullmatch("'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",v)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),v)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Tables','--',*names,stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    added={l.split('adding thmDecl ',1)[1].split()[0] for l in out.splitlines() if 'adding thmDecl ' in l}
    require(set(names)<=added and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Tables.v')
    (d/'Detail.v').write_text('Require Tables.\n'+''.join('Print Assumptions Tables.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Tables')
    print('PASS Rocq receipt and dependency check',digest(d/'Tables.v'),flush=True)

if __name__=='__main__':
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        prepare(d)
        check(d)
    print('PASS all three linked claims, full page 29, local page 9, prefix 00, packet 001001. Four alterations rejected per reader.')
