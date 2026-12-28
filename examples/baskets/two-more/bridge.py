"""Proof that zero overlap fits exactly when a single added voice suffices and the top bin is empty."""
from tempfile import TemporaryDirectory
from pathlib import Path
from verify import common,require,run,digest,ROOT
from crosscheck import prepare
import shutil,re

def check(d):
    source=ROOT/'link'
    for name,h in [
        ('PictureDay.lean','8a90b50309c9526b8cf3642b17050a557cc78990768dca224db8760d7a7f4a60'),
        ('PictureDay.v','f22a9eb293bdd5f8fb6e5d67830e579572dc5ba723bf6397c141ba293e098a4f'),
        ('PictureDay.terms','c034d407ee1d9f22e86b05bd0cfba7c1f043343296774e5f672f715653742b9c')]:
        require(digest(source/name)==h,'Different earlier proof')
        shutil.copyfile(source/name,d/name)
    run(d,'lean','-j2','-DwarningAsError=true','-o','PictureDay.olean','PictureDay.lean')
    run(d,'rocq','c','-q','PictureDay.v')
    body=(source/'Carry.terms').read_text()
    files={}
    names=['row_before','row_end','sum_empty','carry_law']
    for ext in ['lean','v']:
        code=(source/('Carry.'+ext)).read_text()
        kind='def' if ext=='lean' else 'Definition'
        require(code.count(kind+' CarryLaw : Prop :=\n'+body)==1,'common claim')
        require(re.findall('^(?:theorem|Theorem) (\\w+)',code,re.M)==names,'inventory')
        require(not re.search(r'\b(axiom|Axiom|admit|Admitted|sorry|unsafe|native_decide|Abort|Parameter)\b',code),'untrusted proof')
        files['Tables.'+ext]=code.encode()
        print(ext,digest(source/('Carry.'+ext)))
    # The same replay driver consumes the concrete files under its fixed name Tables.
    # It normally asks for ten concrete helpers. Here audit just the four bridge names.
    replay_link(d,files,names)
    for ext,cmd in [('lean',['lean','-j2','-DwarningAsError=true']),('v',['rocq','c','-q'])]:
        code=files['Tables.'+ext].decode()
        for fragment,rewrite in [('(eqN (b (successor (successor n))) zero)','(eqN zero zero)'),
                                 ('(TwoMore.Occurs (successor n) a b zero)','(TwoMore.Occurs (successor n) a b one)')]:
            require(code.count(fragment)==1,'mutation')
            name='Wrong.'+ext
            (d/name).write_text(code.replace(fragment,rewrite))
            msg=run(d,*cmd,name,error=True)
            pos=re.search(r'Wrong\.lean:(\d+):' if ext=='lean' else r'Wrong\.v", line (\d+),',msg)
            first=next(i for i,line in enumerate(code.splitlines(),1) if 'theorem carry_law' in line.lower())
            require(pos and int(pos[1])>first and
                    not re.search('timeout|syntax error|unknown identifier|not found|heartbeats',msg,re.I),msg[:500])
            print('REJECT',ext,rewrite, 'in proof at',pos[1])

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
    print('PASS CarryLaw linking PictureDay and TwoMore. Both mutations rejected in each prover.')
