"""Generate explicit formal equalities from the normalized observation table."""
import re,shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from verify import ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ,common
from check import load,columns,DATA

def claims(cols):
    rows={}
    # Include both successful commands separately even though they induce the same partition.
    for name,col in cols.items():
        view='anyone' if name in ('Edit','Info') else name
        rows['measured_'+name.lower()]=(f'project {view} (entries 6)',col)
    for t in ['Edition','Image','Profile','triv']:
        values=cols[t] if t!='triv' else list(range(6))
        for obs in ['Image','Warning','Edition','Profile','Edit']:
            view='anyone' if obs=='Edit' else obs
            for x in range(max(cols[obs])+2):
                vals=[a for a,b in zip(values,cols[obs]) if b==x]
                # Canonical order in the formal distinct function retains the final occurrence.
                answers=[a for j,a in enumerate(vals) if a not in vals[j+1:]]
                rows[f'by_{t.lower()}_{obs.lower()}_{x}']=(f'Possible 6 {t} {view} {x}',answers)
    return rows

def all_names(rows):return list(rows)
def render(rows,lean):
    lines=['import WhichReader\nopen RunNames WhichReader' if lean else
           'From Stdlib Require Import List.\nImport ListNotations.\nRequire Import RunNames WhichReader.']
    for name,(expr,values) in rows.items():
        rhs='['+(', ' if lean else ';').join(str(x) for x in values)+']'
        if lean:lines.append(f'theorem {name} : {expr} = {rhs} := by rfl')
        else:lines.append(f'Theorem {name} : {expr} = {rhs}. Proof. reflexivity. Qed.')
    return '\n'.join(lines)+'\n'

def sources(rows):
    return {'Tables.lean':render(rows,True).encode(),'Tables.v':render(rows,False).encode()}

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

def replay(d,files,rows,extras=()):
    # Always compile freshly constructed proof terms, even during a comparison.
    for name in ('Tables.lean','Tables.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Tables.olean','Tables.lean')
    names=all_names(rows)+list(extras)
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
    rows=claims(columns(load(DATA.read_bytes())))
    require(len(rows)==74,'projection count')
    files=sources(rows)
    for f,b in files.items():
        require((ROOT/'examples'/f).read_bytes()==b,'stale projections')
    with TemporaryDirectory() as td:
        d=Path(td)
        prepare(d)
        replay(d,files,rows)
        for name,fake in [('measured_image',[0,1,2,3,4,5]),('measured_edit',[0,0,0,0,1,1]),
                          ('by_edition_image_2',[1]),('by_edition_image_4',[0]),
                          ('by_image_edition_0',[0]),('measured_warning',[0]*6)]:
            bad={name:(rows[name][0],fake)}
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                raw=render(bad,lean)
                (d/cmd[-1]).write_text(raw)
                msg=run(d,*cmd,error=True)
                ln=len(raw.splitlines())
                require((f'Wrong.lean:{ln}:' if lean else f'Wrong.v", line {ln},') in msg and
                        not re.search('timeout|heartbeat|unknown|syntax error',msg,re.I),msg[:600])
                print('REJECT',cmd[-1],name,fake)
        print('PASS',len(rows),'formal equalities in each language, 6 deliberately changed tables rejected per language.')
