"""Check the extra privacy statement independently of the real-number proof import."""
from kernel import PARENT, CORE, ROOT, run, require, source, digest
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil, re

laws=['restrict_law','common_law','at_most_one_law','first_table_law','sharp_law']
keys=['SeatPrivacy.'+n for n in laws]
for lang in ('lean','rocq'):
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        lean=lang=='lean'
        if lean:
            shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for k in PARENT+CORE+['SeatPrivacy']:
            f=source(lang,k)
            if k=='SeatPrivacy':
                f=ROOT/'privacy'/lang/f.name
                text=f.read_text()
                require(re.findall(r'(?m)^(?:theorem|Theorem|Lemma) (\w+)',text)==laws,lang)
                require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',text,re.I),f)
                print('Source',f.name,digest(f))
            shutil.copyfile(f,d/f.name)
            if lean:run(d,'lean','-j2','-DwarningAsError=true','-o',k+'.olean',f.name)
            else:run(d,'rocq','c','-q',f.name)
        if lean:
            (d/'Read.lean').write_text('import SeatPrivacy\n'+''.join('#print axioms '+k+'\n' for k in keys))
            report=run(d,'lean','-o','Read.olean','Read.lean').splitlines()
            require(len(report)==len(keys),'Lean inventory')
            for key,line in zip(keys,report):
                print(line)
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
                require(m and m[1]==key and (not m[2] or set(m[2].split(', '))<={'propext','Quot.sound','Classical.choice'}),key)
            export=d/'terms.ndjson'
            with export.open('xb') as f:run(d,'leanexport','Read','--',*keys,stream=f)
            h=digest(export)
            require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(export)),h)
            out=run(d,'lean4lean','-v','--import',str(export))
            seen={l.split('adding thmDecl ',1)[1].split()[0] for l in out.splitlines() if 'adding thmDecl ' in l}
            require(set(keys)<=seen and h==digest(export),'second reader')
            print('PASS leanchecker and lean4lean on five privacy results',h)
        else:
            (d/'Read.v').write_text('Require SeatPrivacy.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
            out=run(d,'rocq','c','-q','Read.v')
            require(out.count('Closed under the global context')==len(keys) and 'Axioms:' not in out,keys)
            run(d,'rocqchk','-silent','SeatPrivacy')
            print('PASS rocqchk on five closed statements',' '.join(keys))
