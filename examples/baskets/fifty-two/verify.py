"""Formal replay for the 52 robust selections and the minimum counterexample family."""
from kernel import ROOT,PARTS,source,digest,require
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,re,shutil,subprocess,os,json

REAL={
  "ExactCell": [
    "read_law",
    "mimic_law",
    "sourceX1_law",
    "sourceX2_law",
    "sourceX3_law",
    "sourceX4_law",
    "sourceX5_law",
    "sourceX6_law",
    "sourceX7_law",
    "sourceX8_law",
    "sourceX9_law",
    "sourceX10_law",
    "sourceX11_law",
    "sourceY1_law",
    "sourceY2_law",
    "sourceY3_law",
    "sourceY4_law"
  ],
  "FarSide": [
    "discriminant_law",
    "verdict_law"
  ],
  "Landmarks": [
    "east1_law",
    "east2_law",
    "east3_law",
    "east4_law",
    "east5_law",
    "east6_law",
    "east7_law",
    "east8_law",
    "east9_law",
    "north1_law",
    "north2_law",
    "north3_law",
    "north4_law"
  ],
  "Extrapolate": [
    "box1_law",
    "box2_law",
    "box3_law",
    "box4_law",
    "box5_law",
    "box6_law",
    "box7_law",
    "box8_law",
    "box9_law",
    "box10_law",
    "box11_law",
    "box12_law",
    "box13_law"
  ],
  "ExtrapolateII": [
    "box14_law",
    "box15_law",
    "box16_law",
    "box17_law",
    "box18_law",
    "box19_law",
    "box20_law",
    "box21_law",
    "box22_law",
    "box23_law",
    "box24_law",
    "box25_law",
    "box26_law"
  ],
  "ExtrapolateIII": [
    "box27_law",
    "box28_law",
    "box29_law",
    "box30_law",
    "box31_law",
    "box32_law",
    "box33_law",
    "box34_law",
    "box35_law",
    "box36_law",
    "box37_law",
    "box38_law",
    "box39_law"
  ],
  "ExtrapolateIV": [
    "box40_law",
    "box41_law",
    "box42_law",
    "box43_law",
    "box44_law",
    "box45_law",
    "box46_law",
    "box47_law",
    "box48_law",
    "box49_law",
    "box50_law",
    "box51_law",
    "box52_law"
  ],
  "FieldTest": [
    "include_law",
    "union_law",
    "more_law",
    "less_law",
    "veto_law",
    "remove_law",
    "readY_law",
    "ready_law",
    "select1_law",
    "select2_law",
    "select3_law",
    "select4_law",
    "select5_law",
    "select6_law",
    "select7_law",
    "select8_law",
    "select9_law",
    "select10_law",
    "select11_law"
  ],
  "Winners": [
    "win1_law",
    "win2_law",
    "win3_law",
    "win4_law",
    "win5_law",
    "win6_law",
    "win7_law",
    "win8_law",
    "win9_law",
    "win10_law",
    "win11_law",
    "win12_law",
    "win13_law",
    "win14_law",
    "win15_law",
    "win16_law",
    "win17_law",
    "win18_law",
    "win19_law",
    "win20_law",
    "win21_law",
    "win22_law",
    "win23_law",
    "win24_law",
    "win25_law",
    "win26_law",
    "win27_law",
    "win28_law",
    "win29_law",
    "win30_law",
    "win31_law",
    "win32_law",
    "win33_law",
    "win34_law",
    "win35_law",
    "win36_law",
    "win37_law",
    "win38_law",
    "win39_law",
    "win40_law",
    "win41_law",
    "win42_law",
    "win43_law",
    "win44_law",
    "win45_law",
    "win46_law",
    "win47_law",
    "win48_law",
    "win49_law",
    "win50_law",
    "win51_law",
    "win52_law",
    "winners_law"
  ],
  "EllipseTest": [
    "climb_law",
    "ellipse_law",
    "rival_law"
  ],
  "Escapes": [
    "escape1_law",
    "escape2_law",
    "escape3_law",
    "escape4_law",
    "escape5_law",
    "escape6_law",
    "escape7_law",
    "escape8_law"
  ],
  "EscapesII": [
    "escape9_law",
    "escape10_law",
    "escape11_law",
    "escape12_law",
    "escape13_law",
    "escape14_law",
    "escape15_law",
    "escape16_law"
  ],
  "EscapesIII": [
    "escape17_law",
    "escape18_law",
    "escape19_law",
    "escape20_law",
    "escape21_law",
    "escape22_law",
    "escape23_law",
    "escape24_law"
  ],
  "EscapesIV": [
    "escape25_law",
    "escape26_law",
    "escape27_law",
    "escape28_law",
    "escape29_law",
    "escape30_law",
    "escape31_law"
  ],
  "FiftyTwo": [
    "negatives_law",
    "above_law",
    "below_law",
    "entire_law",
    "only_law",
    "count_law",
    "classification_law"
  ],
  "HardCases": [
    "triple_law",
    "hard_law",
    "retained_law",
    "distinct_law"
  ],
  "ThirtyOne": [
    "link_law",
    "assemble_law",
    "supply_law",
    "charge_law",
    "minimum_law"
  ],
  "ElevenLabels": [
    "check_law",
    "readback_law",
    "positions_law",
    "injective_law"
  ]
}
KEYS=[k+'.'+v for k in REAL for v in REAL[k]]
ALL=[k+'.'+v for k in PARTS for v in PARTS[k]]+KEYS

CLOSED={'ElevenLabels.check_law','ElevenLabels.readback_law'}
BASIC={'FieldTest.include_law','FieldTest.union_law'}|{'FieldTest.select'+str(j)+'_law' for j in range(1,12)}
IVT={'ExactCell.mimic_law','EllipseTest.rival_law','FiftyTwo.negatives_law','FiftyTwo.below_law',
     'FiftyTwo.entire_law','FiftyTwo.only_law','FiftyTwo.count_law','FiftyTwo.classification_law',
     'HardCases.hard_law','HardCases.distinct_law','ThirtyOne.supply_law','ThirtyOne.charge_law','ThirtyOne.minimum_law'}
IVT.update(x for x in KEYS if x.startswith('Escapes'))

def paths():
    # A built Mathlib checkout and its Lake siblings are sufficient. No download.
    pins=json.loads((ROOT/'common/mathlib.json').read_text())
    path=Path(os.environ.get('PEAR_MATHLIB',ROOT/'.lake/packages/mathlib')).resolve()
    require(path.is_dir(),'Set PEAR_MATHLIB to the pinned Mathlib checkout. See README.md.')
    folders=[]
    for key,revision in pins.items():
        p=path if key=='mathlib' else path.parent/key
        got=subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
        require(got==revision,(key,got,revision))
        folder=p/'.lake/build/lib/lean'
        require(folder.is_dir(),key+' must be built')
        folders.append(str(folder))
        print('Git revision',key,got)
    return folders

def common():
    pins=(ROOT/'common/B93.sha256').read_text().splitlines()
    require(len(pins)==53,'pin count')
    for line in pins:
        h,src=line.split()
        require(digest(ROOT/src)==h,src)
    lines=(ROOT/'common/FiftyTwo.terms').read_text().splitlines()
    require(lines[1::2]==ALL and len(set(ALL))==224 and len(lines)==448,'combined inventory')
    for lang in ['lean','rocq']:
        for k in REAL:
            f=source(lang,k)
            code=f.read_text()
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',code,re.I),k)
            require(re.findall(r'(?m)^(?:theorem|Theorem|Lemma) (\w+)',code)==REAL[k],k)
            print('Source',f.name,digest(f))
        for k,count in [('ExactCell',2),('EllipseTest',3)]:
            specs=(ROOT/'common'/(k+'.defs')).read_text().split('@@ ')[1:]
            require(len(specs)==count,k)
            code=source(lang,k).read_text()
            for spec in specs:
                header,body=spec.rstrip().split('\n',1)
                if lang=='rocq':
                    header=header.replace('Bool','bool')
                text=('def ' if lang=='lean' else 'Definition ')+header+' :=\n'+body+('\n' if lang=='lean' else '.\n')
                require(code.count(text)==1,(lang,k,header))
    print('PASS combined inventory of 224 names and 5 definitions. Compare the written hypotheses too.')

def check(mode,dual=True):
    with TemporaryDirectory() as t:
        d=Path(t)
        lean=mode=='lean'
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d)]+(paths() if lean else [])))
        def run(*cmd,stream=subprocess.PIPE):
            r=subprocess.run(cmd,cwd=d,env=env,stdout=stream,stderr=subprocess.PIPE,timeout=3500)
            text=((r.stdout or b'')+r.stderr).decode('utf8','replace')
            require(r.returncode==0 and not re.search(r'warning[: ]|\badmitted\b|sorryAx',text,re.I),
                    (cmd,text[:500],text[-440:]))
            return text
        if lean:shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        version=run('lean' if lean else 'rocq','--version').strip()
        require(('4.37.0-rc1' if lean else '9.3.1') in version,version)
        print(version)
        for k in ["ClockAlgebra","ClockRank","Crossings","ImageForm","FourSigns","ConicClock","WallTimes","TimeBoxes","ClockFaces","ThreeKnots","FourY","ThreeX","Secants","Parabola","FewValues","PickEvents","BowForm","Cap","BandTable","SwapY","FourRivals","TileChoice","AllFour","FineWindows","OneAway","Survival"]+list(PARTS)+list(REAL):
            p=source(mode,k)
            shutil.copyfile(p,d/p.name)
            if lean:run('lean','-j2','-DwarningAsError=true','-o',k+'.olean',p.name)
            else:run('rocq','c','-q',p.name)
        if lean:
            (d/'RealAudit.lean').write_text('import ElevenLabels\n'+''.join('#print axioms '+x+'\n'for x in KEYS))
            info=run('lean','-o','RealAudit.olean','RealAudit.lean').strip().splitlines()
            require(len(info)==len(KEYS),'Lean audit')
            for key,row in zip(KEYS,info):
                print(row)
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",row)
                require(m and m[1]==key and set(m[2].split(', ') if m[2] else [])<=
                        {'propext','Classical.choice','Quot.sound'},key)
            if dual:
                dest=d/'terms.ndjson'
                with dest.open('xb') as f:run('leanexport','RealAudit','--',*KEYS,stream=f)
                h=digest(dest)
                require('Lean default kernel accepts' in run('leanchecker','--from-export',str(dest)),'kernel')
                msg=run('lean4lean','-v','--import',str(dest))
                added={l.split('adding thmDecl ',1)[1].split()[0] for l in msg.splitlines() if 'adding thmDecl ' in l}
                require(set(KEYS)<=added and h==digest(dest),'second reader')
                print('PASS both Lean readers on the same real export',h)
        else:
            (d/'RealAudit.v').write_text('Require ExactCell FarSide Landmarks Extrapolate ExtrapolateII ExtrapolateIII ExtrapolateIV FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo HardCases ThirtyOne ElevenLabels.\n'+''.join(
                'Goal True. Proof. idtac "CHECK '+k+'". exact I. Qed.\nPrint Assumptions '+k+'.\n' for k in KEYS))
            info=run('rocq','c','-q','RealAudit.v').split('CHECK ')[1:]
            require(len(info)==len(KEYS),'Rocq audit')
            for key,r in zip(KEYS,info):
                name,body=r.split('\n',1)
                require(key==name.strip(),key)
                print(key,body.strip())
                allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
                if key in CLOSED:
                    require(body.strip()=='Closed under the global context',key)
                    continue
                if key in BASIC:allowed.remove('FunctionalExtensionality.functional_extensionality_dep')
                if key in IVT:allowed.add('ClassicalDedekindReals.sig_not_dec')
                require(set(re.findall(r'(?m)^([\w.]+)\s*:',body.split('Axioms:',1)[1]))==allowed,key)
            if dual:
                run('rocqchk','-silent','ElevenLabels')
                print('PASS rocqchk including all 52 winning designs and 31 elliptical rivals results.')
        print('PASS',mode,'all',len(KEYS),'real-layer results including FiftyTwo.classification_law and ThirtyOne.minimum_law')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--only',choices=['lean','rocq','contract'])
    p.add_argument('--compile-only',action='store_true',help='Compile and inspect assumptions, skipping extra kernel replays.')
    a=p.parse_args()
    common()
    for mode in ['lean','rocq']:
        if a.only in (None,mode):check(mode,not a.compile_only)
