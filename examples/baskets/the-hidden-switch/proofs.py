"""Check the hidden state, mode alignment and two-state budgets on the previous pinned model."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re,shutil,sys
here=Path(__file__).resolve().parent
desk=here.parent
bench=desk/'where-to-cut'
sys.path.insert(0,str(bench))
from verify import pins,src,run,need,sha,previous
pins.update({
 "Interval.lean": "376a2a08b1d3f9a67e65a0c5438e153b6503eabf04bd75a902a61ece9a309036",
 "Position.lean": "203833d47eba0e31aecb874bcfc75168cf7889c9aa6bf274dd80a55863f69dc4",
 "Quotes.lean": "2f022b54f752123892f7f20078b0319c1a0037a70074d5dbf18d7c842cc76aef",
 "Routing.lean": "bfdd933824c4b06b522a990108db0d87beac0ebd27d7bfcdb06c7fd1e7886f3e",
 "Grants.lean": "ddaa6773d92bcd25a4f8c8e81b5ec910c49ad9a65688ec8b12883089dd2231fa",
 "Panel.lean": "f541215f806167d9b93142f3b79c0afe84f90cd8e832b20bf260501501bfc279",
 "Calibration.lean": "48ca9a721cf1aafe94acefac288c33872b6f1fe9d18a6a5bc3ee28802ad1a26a",
 "Interval.v": "3353bbc995412ac39bfb0d659129bcb46cb0149fbb589f5c29a2e8eb08d2d968",
 "Position.v": "6ab03e84b39e88551d9facfa7844c355cf10cdc3a9de88aecefc8df28bf97d74",
 "Quotes.v": "02083692ef122bd2e015c08d77077d9462a6dc3de7f3eb2f3b84527abbf8b1bb",
 "Routing.v": "9901d0f99b3331461689bde56afd022b11b746bd513f1c6b8a3c728b2d804ecc",
 "Grants.v": "08a6e8694116e8208c6ae0607beb1c074c0f6b8c33620974c428511b89d77dab",
 "Panel.v": "3ed95fe155371a96094017bd122594abfe3fbb229efaad74d7ca8ee800a4d7ec",
 "Calibration.v": "8d2f7a603a266bab519bed3591c2f5681bdb3aaa616253bb6b55be5267af4495"
})
bridge=['Interval','Position','Quotes','Routing','Grants','Panel','Calibration']
pins.update({
 "Columns.lean": "7da039832b64c657044fefa8262e253d46966e8a2195291f2942028b7fe47436",
 "Omissions.lean": "c0c9219a59fd5c73b708715b12d99e263ed5c3667e878e8016d215bde038bf88",
 "Edges.lean": "1e74d6f135548c09a4b64c42c773deaa97b7037568b0d03b31df8c127e0ca893",
 "Bill.lean": "0484bbd4c6fdc7adc10683872e74f8bff2b6867fbba906470e850d05841e4db4",
 "Frontier.lean": "b7ef0d86b51d157ac30d05442ac24d6ff51f22de6fcbec7835fcbe6dddef8c68",
 "Direct.lean": "324baa09d46fc2db81cb6ba4db2d6305bf53ba228d5b3d515942b3473c7ce9f6",
 "Columns.v": "85c6727fb45a1bfde297efcaeca4b6e9a6ca7a22561be525c234321fcc8a958a",
 "Omissions.v": "9735b0ecee83fd33e71b318e88003df66b223cc09e0677208a91b3b4ac64c8dd",
 "Edges.v": "7cd7d59fb99ad904fd3437fb05f19a69465b7d80eb01fc75fa69fdad5e774335",
 "Bill.v": "ad325a03bb0c3b41b83793fefb190598e1de43aee3f7f4a57743227147d053db",
 "Frontier.v": "48c0116071e650aa30013176e7751a13d0289668dae8fc98943e5d9cb4b7b8ed",
 "Direct.v": "1f97991e2b888c6b5d3cff79843d412ee591c13ef17147b77d631f6aaea08b96",
 "Calendar.lean": "07f78cb1c3478900fa9671a140129a3204844c5a04bd3b9702e4e267c6ab570d",
 "Fingerprint.lean": "a17f4db0c256e7b452f339187f64c2cb4b01b5c335fceb1b5e506b8549aab2b4",
 "Partner.lean": "f8248a52c1b2c9a2989ed9cbeb063b26a85740e8a0c65d995e6323c20924f6f6",
 "Dispatch.lean": "2522ebd4fd65e16d4133edb91fa37d560f18e61578628edbfd0e98a9588ad755",
 "Calendar.v": "58193515f7a4a572d69f45957b4a09fb02ec8557b5366aa3fdbd35e64f5e5d45",
 "Fingerprint.v": "0a22af897d89a9dddcaa3d9813acbc679580b2a390b4063b0adcceee9f74aab6",
 "Partner.v": "cda6cac6899875bdda3f2dfd334f1141ab3805a765c54d6507a0f8dcd013370b",
 "Dispatch.v": "0106accba4719adb642e1bf6083d212da1f85ac0cb29f1a4fdfac567d5197d10"
})
prior=['Columns','Omissions','Edges','Bill','Frontier','Direct']
calendar=['Fingerprint','Partner','Dispatch','Calendar']
study=["Switch","TwoStates","ThirtyOne","Sight","Mirror","Links","ModePairs","Double"]
variants=[
 ('Switch','SymbolsLaw','(Size n k c w)','(successor (Size n k c w))','symbols_law'),
 ('TwoStates','CommonLaw','(Cell m a b)','(Cell m b a)','common_law'),
 ('ThirtyOne','CeilingLaw','leN wanted thirtyOne','leN wanted thirty','ceiling_law'),
 ('ThirtyOne','EveryLaw','leN twentyEight slots','leN (successor twentyEight) slots','every_law'),
 ('Sight','DirectLaw','leN eightySix cost','leN high cost','direct_law'),
 ('Mirror','WrongLaw','deny (aware reserve reserve fortyTwo (Spin (singleton fifteen)))','deny (aware reserve reserve fortyTwo (Spin empty))','wrong_law'),
 ('Links','ThirtySixLaw','leN thirtySix limit','leN (successor thirtySix) limit','thirty_six_law'),
 ('ModePairs','SpareLaw','ltN fourteen slots','leN fourteen slots','spare_law'),
 ('Double','FullPriceLaw','leN fast cost','leN slow cost','full_price_law'),
 ('Double','DeviceLaw','leN slow cost','leN fast cost','device_law')]
def resolve(stem,lang):
    if stem in study:return here
    if stem in bridge:return bench
    if stem in prior:return desk/'price-of-a-call'
    if stem in calendar:
        base=desk/'two-dates-at-a-time'/lang
        return base if stem=='Calendar' else base/'pinned'
    return src(stem,lang)
def statements():
    bodies={}
    for stem in study:
        blocks=[q.strip().split('\n',1) for q in (here/(stem+'.terms')).read_text().split('@@ ') if q.strip()]
        for file,head,end in [(stem+'.lean','def','\n\n'),(stem+'.v','Definition','\n.\n')]:
            text=(here/file).read_text()
            for n,body in blocks:
                match=re.search('(?m)^'+head+' '+n+r' : ([^\n]+) :=\n',text)
                need(match and text[match.end():].startswith(body+end),n)
        print('PASS shared bodies',len(blocks),stem,sha(here/(stem+'.terms')),flush=True)
        for n,body in blocks:
            need(n not in bodies,n)
            bodies[n]=body
    need(len(bodies)==61 and sum(k.endswith('Law')for k in bodies)==36,'statements')
    return bodies
def verify(lang,bodies):
    lean=lang=='lean';ext='.lean'if lean else '.v'
    with TemporaryDirectory()as folder:
        d=Path(folder)
        def build(stem,fail=False):
            if lean:return run(d,'lean','-j1','-DwarningAsError=true','-o',stem+'.olean',stem+ext,bad=fail)
            return run(d,'rocq','c','-q',stem+ext,bad=fail)
        print(run(d,'lean'if lean else'rocq','--version').strip())
        deps=(['TwoReadings']if lean else[])+['RunNames','Retired','CompleteTable','Keep','Roof','Window','Faces']+previous+['LineItems','Shortest']+bridge+prior+calendar
        names=[];qualified=[]
        for stem in deps+study:
            file=resolve(stem,lang)/(stem+ext)
            if stem in deps:
                need(sha(file)==pins[file.name],'pin drift '+file.name)
                if stem in ('RunNames','LineItems'):
                    for folder in (['which-quote','no-shorter-list'] if stem=='RunNames'else['no-shorter-list']):
                        need(sha(file)==sha(desk/folder/lang/'pinned'/file.name),'shared source drift')
            elif stem in study:
                code=file.read_text()
                need(not re.search(r'\b(admitted|sorry|admit|axioms?|unsafe|native_decide|native_compute|parameters?|vm_cast_no_check)\b',code,re.I),'unexpected shortcut')
                found=re.findall(r'(?m)^theorem (\w+)'if lean else r'(?m)^(?:Lemma|Theorem) (\w+)',code)
                names+=found
                qualified += [stem+'.'+x for x in found]
            print('Source',file.name,sha(file),flush=True)
            shutil.copyfile(file,d/file.name)
            build(stem)
        need(len(set(names))==len(names)==64,names)
        need(sum(x.endswith('_law') for x in names)==36,names)
        if lean:
            names=['Switch.'+s for s in names]
            (d/'Audit.lean').write_text('import Links\nimport Double\n'+''.join('#print axioms '+s+'\n'for s in names))
            report=build('Audit').splitlines()
            for name,line in zip(names,report,strict=True):
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
                need(m and m[1]==name and (not m[2] or set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}),line)
                print(line)
            if '--dual'in sys.argv:
                data=d/'export.ndjson'
                with data.open('xb')as out:run(d,'leanexport','Audit','--',*names,out=out)
                h=sha(data)
                need('Lean default kernel accepts'in run(d,'leanchecker','--from-export',str(data)),'Lean kernel failed')
                logs=run(d,'lean4lean','-v','--import',str(data))
                covered={s.split('adding thmDecl ',1)[1].split()[0] for s in logs.splitlines()if 'adding thmDecl 'in s}
                need(set(names)<=covered and h==sha(data),'export coverage')
                print('PASS leanchecker and lean4lean on same export',h,flush=True)
        else:
            (d/'Audit.v').write_text('Require Switch TwoStates ThirtyOne Sight Mirror Links ModePairs Double.\n'+''.join('Print Assumptions '+s+'.\n'for s in qualified))
            report=build('Audit')
            need(report.count('Closed under the global context')==len(names) and 'Axioms:'not in report,report[:500])
            run(d,'rocqchk','-silent','Links','Double')
            print('PASS rocqchk and closed assumptions',*names,flush=True)
        if '--mutate'in sys.argv:
            for stem,title,old,new,target in variants:
                code=(d/(stem+ext)).read_text()
                block=bodies[title]
                need(code.count(block)==block.count(old)==1,title)
                alt=code.replace(block,block.replace(old,new))
                (d/('Bad'+ext)).write_text(alt)
                msg=build('Bad',True)
                loc=int(re.search(r'Bad\.lean:(\d+):'if lean else r'Bad\.v", line (\d+),',msg)[1])
                before=alt.splitlines()[:loc]
                where=[s.split()[1]for s in before if s.startswith(('theorem ','Lemma ','Theorem '))]
                need(where and where[-1]==target,(target,loc,msg[:460]))
                print('REJECT',ext,title,old,'->',new,'in proof',target,'line',loc,flush=True)
        print('PASS',lang,len(names),'named declarations')
if __name__=='__main__':
    b=statements()
    if '--rocq-only'not in sys.argv:verify('lean',b)
    if '--lean-only'not in sys.argv:verify('rocq',b)
