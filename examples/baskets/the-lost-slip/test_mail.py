"""Regression tests for the handoff and its authority. The received mail and price live outside the file."""
from lostmail import encode,parse,slips,need,compare_report,report,line,shapes
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,json,sys
here=Path(__file__).resolve().parent
examples=here/'examples'
fixtures={
 'first':('- 2,2,2,2,2,2',1,'unique'),
 'one':('- 2,2,2,2,2,3',1,'unique'),
 'two':('- 2,2,2,2,2,3',2,'open'),
 'anchor':('2,2,4,4,4,6,6 16,16,16,16,16,16',1,'unique'),
 'foreign':('42 2,2,2,2,2,3',1,'none'),
 'overlap':('- 3,3,3,3,4,4,4,4,6,6,42',1,'unique'),
 'gap':('- 2,2,2,2,5,5,8,8,9',1,'unique'),
 'large':('- 2,2,5,5,5,5,8,8,8,8,9',1,'unique'),
 'no-room':('- 2,2,2,2,2,3',0,'none')}
def called(raw,k,p,exitcode):
    r=subprocess.run([sys.executable,'-B',str(here/'lostmail.py'),*raw.split(' '),'--budget',str(k),'--compare',str(p)],
        capture_output=True,timeout=20)
    need(not r.stderr and r.returncode==exitcode,(raw,exitcode,r.stdout[:140],r.stderr[:170]))
    return json.loads(r.stdout)
def run():
    seed='--seed' in sys.argv
    if seed:examples.mkdir(exist_ok=True)
    for key,(raw,k,status) in fixtures.items():
        p=examples/(key+'.json')
        d=report(parse(raw),k)
        need(d['status']==status,(key,d))
        if seed and not p.exists():
            with p.open('x',encoding='utf-8',newline='\n')as f:f.write(json.dumps(d,indent=2)+'\n')
        compare_report(p,d)
        need(called(raw,k,p,0 if status=='unique'else 1)==json.loads(p.read_bytes()),key)
    need([v['lengths']for v in json.loads((examples/'two.json').read_bytes())['candidates']]==[[3,3,3],[3,3,5]],'rivals')
    target=examples/'one.json'
    expected=json.loads(target.read_bytes())
    orig=json.dumps(expected)
    variants=[orig.replace('"maxEdits": 1','"maxEdits": '+w)for w in ['true','1.0','1e0','null','0','-1','NaN','"1"']]
    variants+=['{"maxEdits":2,'+orig[1:],orig.replace('"status":','"status":"open","status":'),
        orig.replace('"remove": 3','"remove": 4'),orig.replace('[3, 3, 3]','[5, 3, 3]'),
        orig.replace('"restore": 2','"restore": 9'),orig.replace('"envelope": "B"','"envelope": "A"'),
        orig.replace('"unique"','"none"'),orig.replace('"two-bags/1"','"two-bags/2"'),
        orig.replace('"received":','"ignored":'),orig[:-1]+',"extra":7}',orig[:-3],b'\xff',b' '*524289]
    # Three spellings of one and two shadowed keys defeated the original comparator.
    naive=[i for i,s in enumerate(variants[:10])if json.loads(s)==expected]
    need(naive==[0,1,2,8,9],naive)
    with TemporaryDirectory()as td:
        path=Path(td)/'copy.json'
        path.write_text(json.dumps(dict(reversed(list(expected.items()))),indent=4))
        need(called(fixtures['one'][0],1,path,0)==expected,'key order')
        for i,s in enumerate(variants):
            path.write_bytes(s if type(s)==bytes else s.encode())
            r=called(fixtures['one'][0],1,path,2)
            need(r['status']=='invalid',(i,r))
        for raw,k in [(fixtures['one'][0],2),(fixtures['first'][0],1),('- 2,2,2,2,2,3,3',1)]:
            need(called(raw,k,target,2)['status']=='invalid','rebound')
    print('PASS',len(fixtures),'saved cases and a reordered JSON object')
    print('CONTROL five false passes from untyped equality',naive)
    print('PASS rejected',len(variants),'bad files and 3 attempts to reuse a different input or budget')
    # Both reported histories lead to the input. A valid repair need not be the history that happened.
    need(line(parse(fixtures['one'][0]))=='candidate 3,3,3 B 3 2','first')
    need(line(parse('- 2,2,2,2,3,3'))=='candidate 3,3,5 B 0 4','second')
    print('PASS one-slip corrections change direction between the two middle packets')
if __name__=='__main__':run()
