"""Compare the whole earlier codebook at the declared stop and at bit three."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil,re
from certify import generate,compare
from verify import common,require,run,digest,ROOT
from check import build,desk
from crosscheck import prepare,programs,parse

def check(d):
    source=ROOT/'link'
    for name,h in [
        ('TotalFirst.lean','9c6415b87edcde3c34409574d490f538a66ddf3c86dfa9b0c326da776d3ef679'),
        ('TotalFirst.v','5a5d3cedc90fc44249f211835929075449c5350d7f9de6d7345bdd484638c010'),
        ('TotalFirst.terms','14688398f12eb7ad51aabd19411a9f023f327d4229e3e25b71a9adf3bcd74c01')]:
        require(digest(source/name)==h,'Different earlier proof')
        shutil.copyfile(source/name,d/name)
    require(digest(ROOT/'previous/stop.rs')=='af2e49035566a878f14b3f170979d5e85bce8b9ffd78d89c70d1b2164178a5d8','Prior sender')
    require((ROOT/'previous/desk.csv').read_text().splitlines()==
        ['width,6','sizes,1,4,10,12,8','deadlines,3,3,3,3,3','group,2','index,9'],'Source')
    sender=build(d,3,True)
    files,rows=generate((ROOT/'desk.csv').read_bytes(),programs(d))
    compare(ROOT/'examples/desk',files)
    require(parse(rows[0]['request'])==(desk(sender),6,3),'All earlier messages must match')
    for ext in ['v','lean']:(d/('Read55.'+ext)).write_bytes(files['Tables.'+ext])
    for name in ['TotalFirst','Read55']:
        run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
        run(d,'rocq','c','-q',name+'.v')
    terms=(source/'Carry55.terms').read_text()
    parts=re.split(r'^@@ (\w+) (\w+)\n',terms,flags=re.M)
    require(len(parts)==25 and not parts[0],'Bridge declarations')
    paired={}
    names=['old_code','same_book','pause_check','fixed_check','extra_check']
    for ext in ['lean','v']:
        code=(source/('Carry55.'+ext)).read_text()
        kind='def' if ext=='lean' else 'Definition'
        for id,t,body in zip(parts[1::3],parts[2::3],parts[3::3]):
            require(code.count(kind+' '+id+' : '+t+' :=\n'+body)==1,'Missing statement '+id)
        require(re.findall(r'^(?:theorem|Theorem) (\w+)',code,re.M)==names,'Inventory')
        require(not re.search(r'\b(axiom|Axiom|admit|Admitted|sorry|unsafe|native_decide|Abort|Parameter)\b',code),'Unsafe claim')
        paired['Tables.'+ext]=code.encode()
        print(ext,digest(source/('Carry55.'+ext)))
    replay_link(d,paired,names)
    for ext,cmd in [('lean',['lean','-j2','-DwarningAsError=true']),('v',['rocq','c','-q'])]:
        code=paired['Tables.'+ext].decode()
        for fragment,rewrite in [('eqN (words0 i x) (TotalFirst.Word','eqN (words0 i (successor x)) (TotalFirst.Word'),
                                 ('(Early 8 words0)) 48','(Early 8 words0)) 47'),
                                 ('(Early 8 words0 two)) 16','(Early 8 words0 two)) 32'),
                                 ('OnePast.Quiet five 7 three','OnePast.Quiet five six three')]:
            require(code.count(fragment)==1,'mutation')
            name='Wrong.'+ext
            (d/name).write_text(code.replace(fragment,rewrite))
            msg=run(d,*cmd,name,error=True)
            pos=re.search(r'Wrong\.lean:(\d+):' if ext=='lean' else r'Wrong\.v", line (\d+),',msg)
            first=next(i for i,line in enumerate(code.splitlines(),1) if 'theorem same_book' in line.lower())
            require(pos and int(pos[1])>first and not
                    re.search('timeout|syntax error|unknown identifier|not found|heartbeats',msg,re.I),msg[:500])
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
    print('PASS all 35 messages, declared stop, 48 separations at bit three, 7-bit remedy. Four alterations rejected per reader.')
