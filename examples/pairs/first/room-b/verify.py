"""Run local Gen 1 PEAR checks with Python 3.11+, Lean and Rocq.
Read-only kits, temporary builds, no network. Adapted from the Christmas
run-names verifier. The term checker compares wording, not semantic identity.
"""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse, os, re, shutil, subprocess, sys, json

HOME = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
LIBS=""
LEAN_REV = "0b77e12952ad39077d80d8bd6b66d601f225c321"


def require(ok,why):
    if not ok:
        raise ValueError(why)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def clean(s):
    return " ".join(s.split())


def run(d,*cmd,out=None,fail=False):
    env=dict(os.environ,LEAN_PATH=str(d)+LIBS,LEAN_NUM_THREADS="2",PYTHONDONTWRITEBYTECODE="1",
             TMPDIR=str(d),TEMP=str(d),TMP=str(d),GIT_OPTIONAL_LOCKS="0")
    # Match the time allowance to the large closed reductions. Keep
    # the kernel checks and their input sets identical across sizes.
    if cmd[0] in ('leanchecker','lean4lean') and any((d/f).exists() for f in ('OtherFortyThree.lean','DoubleEnd.lean','Savings.lean','AllAtOnce.lean','BothSigns.lean','FewerZeros.lean','ThreeHills.lean','LongerView.lean','PaidWord.lean','FourStreams.lean','MissingSeats.lean','Folding.lean','WholeSums.lean','SixDirections.lean','Seventeen.lean','AtCenter.lean')):
        # On the large 101 witnesses the independent importer took
        # longer than four hours. Leave the duration of these imports to the caller.
        budget=None
    elif cmd[0]=='rocqchk' and any((d/f).exists() for f in ('OtherFortyThree.v','PaidWord.v','FourStreams.v','MissingSeats.v','WholeSums.v','SixDirections.v','Seventeen.v','AtCenter.v')):
        budget=5400
    elif cmd[0]=='lean4lean' and (d/'ThirteenChecks.lean').exists():
        budget=5400
    elif any((d/name).exists() for name in (
            'OddThrough.v','OddThrough.lean','EightPairs.v','EightPairs.lean',
            'ThreeLabels.v','ThreeLabels.lean','LaterLabels.v','LaterLabels.lean',
            'SmallerGap.lean','ExampleTree.lean','ThirteenChecks.v','Tag0.v')):
        budget=900
    else:
        budget=240
    p=subprocess.run(cmd,cwd=d,env=env,stdout=out or subprocess.PIPE,stderr=subprocess.PIPE,
                     timeout=budget)
    msg=((p.stdout or b'')+p.stderr).decode('utf8','replace')
    if fail:
        require(p.returncode!=0 and re.search(r'\berror[:( ]',msg,re.I),str(cmd)+' unexpected acceptance or crash '+msg[-600:])
    else:
        # In TwoPrimes, Admitted is the name of the source predicate.
        # Narrow the exception to that declaration in the Lean replay inventory.
        inspected=msg
        if cmd[0]=='lean4lean':
            inspected=re.sub(r'(?m)^(adding (?:defn|thm)Decl TwoPrimes\.)Admitted(?=\.|$)',
                             r'\1membership',msg)
        require(not p.returncode and not re.search(r'\bwarning:|\badmitted\b|\bsorryAx\b',inspected,re.I),
                str(cmd)+'\n'+msg[:1100]+msg[1100:][-800:])
    return msg


def proof_name(law):
    return re.sub('([a-z0-9])([A-Z])',r'\1_\2',law).lower()


def rocq_type(s):
    s = re.sub(r'\bList\b','list',s).replace('∀ ','forall ')
    return re.sub(r'\bBool\b','bool',re.sub(r'\bNat\b','nat',s)).replace('→','->')


def module_names(meta):
    # A bridge that hides one of its own imports can create an import cycle
    # when the bridge is itself imported by the axiom audit.
    for side in ('lean','rocq'):
        deps=[n for n,_ in meta[side+'Pins']]
        names=[meta['module'],'InspectB',*deps]
        for n in names:
            require(re.fullmatch(r'\w+(?:\.\w+)*',n),'Invalid module name '+n)
        require(len(set(n.casefold() for n in names))==len(names),
                'Module name collision in '+side+' for '+meta['module'])

def contract(folder,meta):
    module_names(meta)
    m=meta['module']
    common=folder/'common'
    terms=(common/(m+'.terms')).read_bytes().decode('utf8')
    parts=re.split(r'(?m)^@@ (\w+) : ([^\n]+)\n',terms)
    require(len(parts)%3==1 and not parts[0], 'Malformed shared term file')
    items=[(a,b,c.rstrip('\n')) for a,b,c in zip(parts[1::3],parts[2::3],parts[3::3])]
    require(len(items)==len({a for a,_,_ in items}) and all(c for _,_,c in items),'Duplicate or empty term')
    laws=[a for a,_,_ in items if a.endswith('Law')]
    require(laws==meta['theorems'] and laws,'Law inventory changed')
    vocab=(common/'Vocabulary.txt').read_bytes().decode()
    require(vocab.startswith('[Lean]\n') and vocab.count('\n[Rocq]\n')==1,'Vocabulary structure')
    both=vocab[7:].split('\n[Rocq]\n')
    for lean,prelude in zip([True,False],both):
        src=folder/('lean' if lean else 'rocq')/(m+('.lean' if lean else '.v'))
        code=src.read_bytes().decode()
        word='def' if lean else 'Definition'
        end='' if lean else '\n.'
        definitions='\n\n'.join(f"{word} {a} : {b if lean else rocq_type(b)} :=\n{c}{end}" for a,b,c in items)
        expected=prelude.rstrip()+'\n\n'+definitions+'\n\n'
        require(code.startswith(expected),'Primitive header, type, order or shared body changed in '+src.name)
        for law in laws:
            n=proof_name(law)
            declaration=f'theorem {n} : {law} := by' if lean else f'Theorem {n} : {law}.'
            require(code.splitlines().count(declaration)==1,'Missing exact theorem '+n+' in '+src.name)
        require(not re.search(r'\b(Admit|Admitted|admit|sorry|axiom|axioms|Axiom|Axioms|Parameter|Parameters|unsafe|native_decide|implemented_by|extern|Abort|native_compute)\b',code),
                'Unexpected proof shortcut '+src.name)
        print('Source',src.name,digest(src))
    print('PASS',len(items),'identical typed bodies including',len(laws),'shared laws',digest(common/(m+'.terms')))
    print('Vocabulary',digest(common/'Vocabulary.txt'))
    print('Laws',' '.join(laws))
    return [proof_name(l) for l in laws]


def legacy(folder,meta):
    binary=os.environ.get('GEN1_ORIGINAL_LEAN','')
    if not binary:
        print('4.24 source check not requested. Set GEN1_ORIGINAL_LEAN for the old compiler.')
        return
    with TemporaryDirectory(prefix="pear-b-old-") as td:
        d=Path(td)
        version=run(d,binary,"--version").strip()
        require("797c613eb9b6d4ec95db23e3e00af9ac6657f24b" in version,version)
        for module,h in meta['leanPins']:
            p=folder/'lean/pinned'/(module+'.lean')
            require(digest(p)==h,'Original module checksum')
            shutil.copyfile(p,d/p.name)
            run(d,binary,'-j2','-DwarningAsError=true','-o',module+'.olean',p.name)
        source=folder/'lean'/(meta['module']+'.lean')
        shutil.copyfile(source,d/source.name)
        run(d,binary,'-j2','-DwarningAsError=true','-o',source.stem+'.olean',source.name)
        print('PASS original',version,'unchanged earlier source and bridge')


def stage(folder,meta,d,lean):
    side,ext=('lean','.lean') if lean else ('rocq','.v')
    for m,h in meta[side+'Pins']:
        require(re.fullmatch(r'\w+(?:\.\w+)*',m),'Invalid module')
        rel=Path(*m.split('.')).with_suffix(ext)
        p=folder/side/'pinned'/rel
        require(digest(p)==h,'Wrong upstream bytes '+str(p))
        (d/rel).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(p,d/rel)
        if lean:
            if m in meta.get('refresh',{}):
                patched=p.read_text(encoding='utf8')
                for old,new,n in meta["refresh"][m]:
                    require(patched.count(old)==n,"Compatibility edit drifted")
                    patched=patched.replace(old,new)
                (d/p.name).write_bytes(patched.encode())
                print('Temporary 4.37 input',p.name,digest(d/p.name),meta['refresh'][m])
            options=[]
            if meta['module']=='Renamed':
                options.append('-s65536')
                if m in {'OneEdge.CutTools','OneEdge.Small'}:
                    data=(d/rel).read_bytes()
                    require(data.count(b'| h n ih =>')==1,'Wrong induction branch '+m)
                    (d/rel).write_bytes(data.replace(b'| h n ih =>',b'| ind n ih =>'))
                    print('Temporary 4.37 induction name',m,digest(d/rel))
                if m in {'OneEdge.Graph','OneEdge.Geometry','OneEdge.Domination','OneEdge.Induced','OneEdge.Neighborhood','OneEdge.Spine'}:
                    options+=['-Dlinter.unusedTactic=false','-Dlinter.unnecessarySeqFocus=false']
                if m=='OneEdge.Carry':options.append('-Dlinter.unnecessarySimpa=false')
                if m=='OneEdge.Tail':options.append('-Dlinter.unusedTactic=false')
                if len(options)>1:print('Original 4.34.1 formatting',m,options[1:])
            if meta["module"]=="CutMenus" and m=="Disagreements":
                options.append("-DmaxHeartbeats=2000000")
                print("Increase Lean elaborator limit for",m,options[0])
            workers='-j2'
            if meta['module'] in ('ThreeHills','LongerView','PaidWord','FourStreams','MissingSeats','Folding','WholeSums','SixDirections','Seventeen','AtCenter'):
                workers='-j1'
                options+=['-s65536','-DElab.async=false']
            if m=='ExampleTree' and h=='4366d77c2269f4d10f82a6803fa27fbc63387e9ffc94ee5d65eda91be34ef1e3':
                workers='-j1'
                options.append('-DElab.async=false')
                print('Serialize the independent kernel computations in ExampleTree')
            if (meta['module']=='FewerZeros' and re.fullmatch(r'(?:Last|CheckGroup|CheckRuns)[0-9]+',m)
                or meta['module']=='ThirteenChecks' and re.fullmatch('BundleRows[0-8]',m)
                or meta['module']=='OtherFortyThree' and
                    re.fullmatch(r'(?:LaneGroup|LanePoint|FruitAt)[0-9]+',m)):
                workers='-j1'
                options.append('-DElab.async=false')
            run(d,'lean',workers,'-DwarningAsError=true',*options,'-o',str(rel.with_suffix('.olean')),str(rel))
        else:
            run(d,'rocq','c','-q',p.name)
        print('Pinned input',p.name,h)
    src=folder/side/(meta['module']+ext)
    shutil.copyfile(src,d/src.name)
    return src


def mutate(src,meta,d,lean):
    code=src.read_bytes().decode()
    first=re.search(r'(?m)^(?:private theorem |theorem |Theorem |Lemma )',code).start()
    first=code[:first].count('\n')+1
    pattern=re.escape(src.name)+(r':(\d+):\d+: error' if lean else r'", line (\d+),')
    args=['lean','-j2',src.name] if lean else ['rocq','c','-q',src.name]
    for label,*variants in meta['controls']:
        old,new=variants[0 if lean else -1]
        require(code.count(old)==1 and old!=new and code.index(old)<len('\n'.join(code.splitlines()[:first-1])),
                f'Bad control {label} in {src.name} count={code.count(old)}')
        (d/src.name).write_bytes(code.replace(old,new).encode())
        msg=run(d,*args,fail=True)
        loc=re.search(pattern,msg)
        require(loc and int(loc[1])>=first,'Wrong failure location '+msg[:450])
        print('REJECT',src.name,label,'in proof at line',loc[1])


def lean_proofs(folder,meta,d,expected,opt):
    m=meta['module']
    if m=='Renamed':
        path=folder/'original.py'
        require(digest(path)=='5e9a21f0cce2cee19fbd3871a599efd576b81be17cd4d5d5455d49bb6befc60f',
                'Changed graph replay')
        print(run(d,sys.executable,'-B',str(path)).strip())
    if meta.get('refresh'):
        if meta.get('refreshFrom'):
            require(meta['refreshFrom']=='4.19.0' and meta['module']=='LastReading' and meta.get('mathlib'),
                    'Unknown historical source edition')
            print('Original compiler 4.19.0 has its own replay in historical.py. This run checks pins and temporary 4.37 edits.')
        else:
            legacy(folder,meta)
    src=stage(folder,meta,d,True)
    version=run(d,'lean','--version').strip()
    require(LEAN_REV in version,'Unexpected Lean version '+version)
    print(version)
    code=src.read_text(encoding='utf8')
    roots=re.findall(r'(?m)^theorem (\w+)',code)
    # The conversion of the twenty cells is also a public helper theorem on #112.
    # Include it in the inventory and in the independent export below.
    inventory=list(expected)+(['table'] if m=='AtCenter' else [])
    require(set(roots)==set(inventory) and len(roots)==len(inventory),'Lean theorem inventory')
    run(d,'lean','-j2','-DwarningAsError=true','-o',m+'.olean',src.name)
    names=[m+'.'+n for n in expected]
    bridges=meta['bridges']
    require(bridges and all(re.fullmatch(r'[\w.]+',n) for n in bridges),'Missing source bridge')
    # Independent of imported name availability, inspect the elaborated proof
    # values for direct references to the earlier result, not mere imports.
    audit=('import '+m+'\nimport Lean.Elab.Command\nimport Lean.Util.FoldConsts\nopen Lean\nrun_cmd do\n'
           '  let env ← getEnv\n  let mut used : NameSet := {}\n')
    for n in names:
        audit+='  let some (.thmInfo th) := env.find? '+chr(96)+n+' | throwError "missing theorem"\n'
        audit+='  used := used ++ th.value.getUsedConstantsAsSet\n'
    for n in bridges:
        audit+='  unless used.contains '+chr(96)+n+' do throwError "missing bridge '+n+'"\n'
    extra=[]
    if m=='BothSigns':
        # The common laws expose three short guard bits and the digit reports.
        # Check the actual input and the conclusions with these premises
        # discharged in the same export as the generic transfer.
        cert=folder/'lean/SignedReceipt.lean'
        require(digest(cert)=='6e4034bb8fe42e0bbd9df7ba78387dfb30a741655608971b4db0890a78a69021','Changed receipt client')
        shutil.copyfile(cert,d/cert.name)
        print('Source',cert.name,digest(cert))
        run(d,'lean','-j1','-DwarningAsError=true','-o','SignedReceipt.olean',cert.name)
        audit='import SignedReceipt\n'+audit
        extra=['SignedReceipt.complete','SignedReceipt.at_all_widths','SignedReceipt.limits','SignedReceipt.price',
               'Ends.criterion','Ends.recorded','Ends.price','Ends.exact_depth','Ends.both','Surplus.final_bits']
    if m=='FewerZeros':
        cert=folder/'lean/CheckedSeats.lean'
        require(digest(cert)=='6ec3717fd0a991d51151bd34266b2ea0230e6e1a1ae8f62eb2cf2da77a68a862','Changed roster client')
        shutil.copyfile(cert,d/cert.name)
        print('Source',cert.name,digest(cert))
        run(d,'lean','-j2','-DwarningAsError=true','-o','CheckedSeats.olean',cert.name)
        audit='import CheckedSeats\n'+audit
        extra=['CheckedSeats.'+s for s in ('credentials','three','full_roster','strong_miss','five','six')]
        extra+=['Endings.exact18','Endings.exact20','ShortRate.cheaper','ShortRate.full_quote']
    if m=='ThreeHills':
        client=folder/'lean/Again.lean'
        require(digest(client)=='3af6162a2900c4a2c123a52c70742fedf61eb37ff1d776a1e4a9e7b53ec5b243','Changed arithmetic client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j2','-DwarningAsError=true','-o','Again.olean',client.name)
        audit='import Again\n'+audit
        extra=['Orchard.supplied','Orchard.original','Orchard.again','Orchard.first_width',
               'Window.Warning.ten_iff','Window.Warning.twelve_iff','Window.Warning.fourteen_iff',
               'Ten.extract_table','Twelve.extract_table','Fourteen.extract_table','Fourteen.issue',
               'OneLess.digit','OneLess.small_signature','OneLess.actual','OneLess.low_zero']
    if m=='LongerView':
        client=folder/'lean/LimitClient.lean'
        require(digest(client)=='8b22eb2d27ea7fda558b765122a874725a63674e697a7923e1c48773ceb7ca89','Changed square client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','LimitClient.olean',client.name)
        audit='import LimitClient\n'+audit
        extra=['SquareView.supplied','SquareView.distances','SquareView.all_scales','SquareView.bounded','SquareView.eventual',
               'Earlier.estimate','Earlier.pass_again','Earlier.improved','Earlier.calibrate','Earlier.frame_price',
               'Earlier.count_input','Earlier.high_input','Window.Beyond.finite_exceptions']
    if m=='PaidWord':
        client=folder/'lean/TwoEnds.lean'
        require(digest(client)=='025ec1bf72317bd467fe078d6a8692c5c4c9176e84c3404a2ac88eee7efa28ad','Changed two-stream client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','TwoEnds.olean',client.name)
        audit='import TwoEnds\n'+audit
        extra=['Extended.supplied','Extended.old','Extended.firstSaving','Extended.lastSaving',
               'Extended.threshold','Extended.sample','ExtraRun.evidence','ExtraRun.check_even',
               'ExtraRun.check_odd','ExtraRun.inherits','ExtraRun.align','ExtraRun.low_even',
               'ExtraRun.low_odd','Receipt.compare','Window.Turn.stream0','Window.Turn.stream1']
    if m=='FourStreams':
        client=folder/'lean/LateWord.lean'
        require(digest(client)=='5c1e4bb41860e287a012c67d205f176e66945ba9baf18fe780c34f8eecbd3493','Changed four-stream client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','LateWord.olean',client.name)
        audit='import LateWord\n'+audit
        extra=['Shifted.receipts','Shifted.old','Shifted.later18','Shifted.later20',
               'Shifted.costs','Shifted.location','Shifted.two_dates','Window.EvenRoot.recovered',
               'Window.EvenRoot.sole_window','EarlySignal.reading18_0','EarlySignal.reading18_1',
               'EarlySignal.reading20_0','EarlySignal.reading20_1','EarlySignal.outside','EarlySignal.account']
    if m=='MissingSeats':
        client=folder/'lean/FourLoss.lean'
        require(digest(client)=='4bacd9531a3a01a112e7fb54412c07ac987b0e0f2945556800907ec13fde2f71','Changed four-loss client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','FourLoss.olean',client.name)
        audit='import FourLoss\n'+audit
        extra=['Paid.local_data','Paid.rows','Paid.joint','Paid.forty_six','Paid.inputs','Paid.formerly',
               'Paid.sooner','Paid.combined','Paid.complete_if','Ticket.from_offer','Ticket.evaluate',
               'Ticket.observations','Ticket.only_one','Ticket.seats','Ticket.tariff',
               'Window.Shorter.prefix_all','Stripes.four_missing_class']
    if m=='Folding':
        client=folder/'lean/TestBoth.lean'
        require(digest(client)=='a15a2818a936318b60ec13f4d1953dc6350406c22ec01a32a102146db361bd11','Changed two-way client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','TestBoth.olean',client.name)
        audit='import TestBoth\n'+audit
        extra=['UseBoth.step','UseBoth.from_inputs','UseBoth.named','UseBoth.match_at','UseBoth.realize',
               'UseBoth.moving','Fold.apart','Fold.across','Fold.neighbor','Fold.build',
               'Fold.data','Fold.actual','Fold.residue','Stripes.Reflection.same_place',
               'Stripes.Reflection.near_loss','Stripes.Lifted.Prefix.taylor','Stripes.Lifted.Prefix.rows']
    if m=='WholeSums':
        client=folder/'lean/RootPatterns.lean'
        require(digest(client)=='bfb3162f883679b5a09bd46c2b1662a3ad436e0fd43c03f7425b396a73601803','Changed whole-pattern client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','RootPatterns.olean',client.name)
        audit='import RootPatterns\n'+audit
        extra=['RootPatterns.supplied','RootPatterns.copies_in_every_window','RootPatterns.original',
               'RootPatterns.increases','RootPatterns.every_finite_sum','RootPatterns.local_positions',
               'RootPatterns.all_four','Orchard.source','Orchard.leading','Orchard.append',
               'Stripes.Slide.multiplier_law','Stripes.Slide.copied','Window.Roots.exact_count']
    if m=='SixDirections':
        client=folder/'lean/CompareSix.lean'
        require(digest(client)=='3fb5a9775a41a9835d23b434eacf20b4de01bde7a7693ce06b588b8302a2b5a6','Changed sextic client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','CompareSix.olean',client.name)
        audit='import CompareSix\n'+audit
        extra=['CompareSix.analytic','CompareSix.workshop','CompareSix.control','CompareSix.contrast',
               'CompareSix.finite_pair','Six.supplied','Six.simple','Six.six','Six.nonreal','Six.true_even',
               'Six.same_mod_two','Six.root_y','Six.difference','Six.hit_any','Stripes.Phase.phase_root',
               'Stripes.Phase.separated','Stripes.Phase.pairs','Window.Roots.exact_count']
    if m=='Seventeen':
        client=folder/'lean/PassOn.lean'
        require(digest(client)=='68e5ab232dd2d5b3c86fd56b61d0b22610d6cfd30dc2f74619bbf90c3ba167e2','Changed scale client')
        shutil.copyfile(client,d/client.name)
        print('Source',client.name,digest(client))
        run(d,'lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','PassOn.olean',client.name)
        audit='import PassOn\n'+audit
        extra=['PassOn.readings','PassOn.original','PassOn.cheaper','PassOn.open_at','PassOn.hit',
               'PassOn.after','PassOn.actual_last','Earlier.count_input','Earlier.earlier','Earlier.improved',
               'Window.BlockPrice.at_scale','Steps.input','Steps.example1','Steps.example2','Steps.example3']
    if m=='AtCenter':extra=['AtCenter.table']
    all_names=names+bridges+extra
    audit+=''.join('#print axioms '+n+'\n' for n in all_names)
    (d/'InspectB.lean').write_text(audit,encoding='utf8')
    lines=run(d,'lean','-j2','-DwarningAsError=true','-o','InspectB.olean','InspectB.lean').splitlines()
    require(len(lines)==len(all_names),'Unexpected axiom report '+str(lines[:6]))
    for name,line in zip(all_names,lines):
        found=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(found and found[1]==name and (not found[2] or set(found[2].split(', '))<=ALLOWED),line)
        print(line)
    print('PASS Lean direct references to',', '.join(bridges))
    if not opt.quick:
        proof=d/'export.ndjson'
        with proof.open('xb') as out:
            # The four original case names in TwoReadings.samples are string literals.
            # Export their constructors and conversions explicitly for literal replay.
            strings=['Char.ofNat','String.ofList','String.toList'] if m=='SameSheet' else []
            run(d,'leanexport','InspectB','--',*all_names,*strings,out=out)
        h=digest(proof)
        if m in ('ThreeHills','LongerView','PaidWord','FourStreams','MissingSeats','Folding','WholeSums','SixDirections','Seventeen','AtCenter'):
            print('Archive for both readers',h,proof.stat().st_size,flush=True)
        require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',proof) and digest(proof)==h,'Lean kernel')
        if m in ('ThreeHills','LongerView','PaidWord','FourStreams','MissingSeats','Folding','WholeSums','SixDirections','Seventeen','AtCenter'):
            print('First reader accepted',h,flush=True)
        second=run(d,'lean4lean','-v','--import',proof)
        if strings:
            defs={s.split()[2] for s in second.splitlines() if s.startswith('adding defnDecl ')}
            require(set(strings)<=defs,'Missing string operations')
            print('Explicit string support in the same export',', '.join(strings))
        more={s.split()[2] for s in second.splitlines() if s.startswith('adding thmDecl ')}
        require(set(all_names)<=more and h==digest(proof),'Second checker inventory')
        print('PASS leanchecker and lean4lean on same export',h,'including',len(names),'local and',len(bridges),'upstream roots')
        if extra:print('PASS added checks in the same export',', '.join(extra))
    if opt.mutate:
        mutate(src,meta,d,True)


def rocq_proofs(folder,meta,d,expected,opt):
    m=meta['module']
    src=stage(folder,meta,d,False)
    version=run(d,'rocq','--version').strip()
    require('9.3.1' in version,'Unexpected Rocq version '+version)
    print(version)
    listed=re.findall(r'(?m)^(?:Theorem|Lemma) (\w+)',src.read_text(encoding='utf8'))
    require(set(expected)<=set(listed) and len(listed)==len(set(listed)),'Rocq theorem inventory')
    run(d,'rocq','c','-q',src.name)
    code='Require '+m+'.\n'
    for n in listed:
        code+='Goal True. Proof. idtac "ROOT '+n+'". exact I. Qed.\nPrint Assumptions '+m+'.'+n+'.\n'
    (d/'InspectB.v').write_text(code,encoding='utf8')
    msg=run(d,'rocq','c','-q','InspectB.v')
    parts=re.split(r'(?m)^ROOT (\w+)\s*$',msg)
    require(parts[1::2]==listed,'Assumption inventory '+msg[:260])
    require(set(meta['classical'])<=set(listed),'Unknown classical exception')
    real=set(meta.get("real",[]))
    trig=set(meta.get("real_decisions",[]))
    basic=set(meta.get("real_basic",[]))
    require(basic<=real and not basic.intersection(trig), "Invalid basic real inventory")
    # The odd allowance source and the roster conversion have independent
    # dependencies. Check their exact union for this one combined result.
    combined={'rows_law'} if m=='MissingSeats' else set()
    require(real<=set(listed) and trig<=real and real.intersection(meta['classical'])==combined,
            'Invalid real-number assumption inventory')
    for n,axioms in zip(parts[1::2],parts[2::2]):
        answer=clean(axioms)
        required=r'Axioms: Classical_Prop.classic : forall P : Prop, P \/ ~ P' if n in meta['classical'] else 'Closed under the global context'
        if n in real:
            required=('Axioms: ClassicalDedekindReals.sig_forall_dec : forall P : nat -> Prop, (forall n : nat, {P n} + {~ P n}) -> {n : nat | ~ P n} + {forall n : nat, P n} FunctionalExtensionality.functional_extensionality_dep : forall (A : Type) (B : A -> Type) (f g : forall x : A, B x), (forall x : A, f x = g x) -> f = g')
            if n in basic:
                required=required.partition(' FunctionalExtensionality.')[0]
            if n in trig:
                required=required.replace('Axioms: ', 'Axioms: ClassicalDedekindReals.sig_not_dec : forall P : Prop, {~ ~ P} + {~ P} ')
            if n in combined:
                required+=r' Classical_Prop.classic : forall P : Prop, P \/ ~ P'
        require(answer==required, n+' unexpected assumptions '+answer)
        print('Rocq',n,answer)
    if not opt.quick:
        # These proof kits evaluate large finite tables inside closed proofs.
        # Keep recursive checking enabled, including on this path.
        reduction=['-bytecode-compiler','yes'] if m in {'CutMenus','TwoDials','SixEndings','ClockTrio','TwoDates','OddThrough','EightPairs','ThreeLabels','LaterLabels','LitShare','OneDepth','LastTwo','FirstRepeat','OneBitMore','LastWait','FourReadings','AllWindows','FiftyFive','ThirteenChecks','OtherFortyThree','Renamed','Savings','BothSigns','FewerZeros','ThreeHills','LongerView','PaidWord','FourStreams','MissingSeats','Folding','WholeSums','SixDirections','Seventeen','AtCenter'} else []
        run(d,'rocqchk',*reduction,'-silent',m)
        print('PASS rocqchk including dependencies',*reduction)
    if opt.mutate:
        mutate(src,meta,d,False)


def mathlib(meta):
    global LIBS
    LIBS=""
    expected=meta.get("mathlib")
    if not expected:return
    paths=[Path(p).resolve() for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p and Path(p).is_dir()]
    lib=next((x for x in paths if (x/"Mathlib/Tactic.olean").is_file()),None)
    require(lib is not None,"Supply compiled Mathlib in LEAN_PATH. On Dust see env-b.sh.")
    rev=subprocess.check_output(["git","-C",lib.parents[3],"rev-parse","HEAD"],env=dict(os.environ,GIT_OPTIONAL_LOCKS="0",GIT_NO_LAZY_FETCH="1"),text=True).strip()
    require(rev==expected=="31ce06eaadf4a200c0e1407c5f10953cf606b8f8","Wrong Mathlib revision")
    LIBS=os.pathsep+os.pathsep.join(map(str,paths))
    print("Compiled Mathlib checkout",rev)


def check_one(folder,opt):
    meta=json.loads((folder/'basket.json').read_text(encoding='utf8'))
    require(re.fullmatch(r'\w+',meta['module']) and folder.name==meta['slug'],'Basket identity')
    print('#%03d'%meta['card'],meta['scope'],flush=True)
    expected=contract(folder,meta)
    if opt.only in ('both','lean'):mathlib(meta)
    jobs=[('lean',lean_proofs),('rocq',rocq_proofs)]
    if meta['module'] in ('ThreeHills','LongerView','PaidWord','FourStreams','MissingSeats','Folding','WholeSums','SixDirections','Seventeen','AtCenter'):jobs.reverse()
    for side,fn in jobs:
        if opt.only in ('both',side):
            with TemporaryDirectory(prefix='pear-b-') as t:
                fn(folder,meta,Path(t),expected,opt)
    print('PASS',folder.name,opt.only,'quick' if opt.quick else 'full','mutations' if opt.mutate else 'no mutations')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('basket',nargs='*',help='Subfolder names. Default all kits next to this program.')
    parser.add_argument('--only',choices=['both','lean','rocq','contract'],default='both')
    parser.add_argument('--quick',action='store_true',help='Compile and inspect assumptions, skip additional kernel replays')
    parser.add_argument('--mutate',action='store_true',help='Also reject every listed semantic change inside a proof')
    flags=parser.parse_args()
    kits=[HOME/k for k in flags.basket] or [p.parent for p in sorted(HOME.glob('*/basket.json'))]
    require(kits and all(p.parent==HOME and re.fullmatch(r'[a-z0-9-]+',p.name) for p in kits),'Use a named local kit')
    for folder in kits:
        check_one(folder,flags)
