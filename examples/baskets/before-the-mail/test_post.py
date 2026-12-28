"""The observations and agreed rule must reach the caller independently."""
from post import here,DOOR,alphabet,examine,parse,need,compare_report
import json,sys,subprocess,tempfile
from pathlib import Path
source=here/'examples'
def filename(m,w):
    return m+(''if w=='-'else'-'+w)+'.json'
def run(raw,m,wire,p,want):
    r=subprocess.run([sys.executable,'-B',str(here/'post.py'),*raw.split(),m,wire,'--compare',p],
                     capture_output=True,timeout=20)
    need(r.returncode==want and not r.stderr,(want,r.returncode,r.stderr[:160],r.stdout[:145]))
    return json.loads(r.stdout)
def test():
    seed='--seed'in sys.argv
    if seed:source.mkdir(exist_ok=True)
    def check(m,w):return examine(parse(DOOR),m,w)
    results={}
    for m,w in alphabet():
        doc=check(m,w)
        results[m+w]=doc['verdict']
        p=source/filename(m,w)
        if seed and not p.exists():
            with p.open('x',encoding='utf8',newline='\n')as f:f.write(json.dumps(doc,indent=2)+'\n')
        compare_report(p,doc)
        read=run(DOOR,m,w,p,int(doc['verdict']!='file'))
        need(read==json.loads(p.read_bytes()),p)
    need(results=={'plain-':'conflict','slips0':'hold','slips1':'file','fives0':'file','fives1':'hold',
                   'chains0':'hold','chains1':'conflict','pooled0':'conflict','pooled1':'conflict',
                   'named00':'hold','named01':'file','named10':'file','named11':'hold'},'decision matrix')
    need(check('slips','1')['candidates'][0]['lengths']==(3,3,9),'15')
    need([c['total']for c in check('fives','1')['candidates']]==[2,2],'ties')
    need([c['total']for c in check('named','11')['candidates']]==[2,2],'tag cost')
    need(check('named','11')['candidates'][0]['closest']==['01','10'],'both ways')
    print('PASS 13 alternative receiver observations of one delivery, all three expected verdicts in this case')
    ordinary=source/'slips-1.json'
    run('- 9,8,8,5,5,3,2,2,2','slips','1',ordinary,0)
    for raw,m,w in [(DOOR,'fives','1'),(DOOR,'slips','0'),(DOOR,'pooled','1'),
                    ('- 2,2,2,2,5,5,8,8,9','slips','1'),(DOOR,'named','1')]:
        need(run(raw,m,w,ordinary,2)['verdict']=='invalid','external mismatch')
    print('PASS in-bag reversal, 5 rejected shifts of evidence or rule')
    with tempfile.TemporaryDirectory()as td:
        path=Path(td)/'test.json'
        doc=json.dumps(check('named','11'))
        shifts=[doc.replace('"wire": "11"','"wire": 11'),doc.replace('"edits": 1','"edits": true'),
          doc.replace('"total": 2','"total": 2.0'),doc.replace('"hold"','"file"'),
          doc.replace('"rule":','"old":'),doc.replace('"01", "10"','"10"'),
          '{"rule":"slips",'+doc[1:],doc[:-2],doc.replace('3, 5, 9','3, 3, 9')]
        for text in shifts:
            path.write_text(text)
            need(run(DOOR,'named','11',path,2)['verdict']=='invalid','accepted changed file')
    print('PASS 9 rejected file mutations, including an omitted convention, duplicate key, switched type and false filing')
    originals=['- 2,2,2,2,5,5,8,8,9','- 2,2,3,3,4,5,5,8,8,9']
    for packet in originals:
        for w in ('00','01','10','11'):
            verdict=examine(parse(packet),'named',w)
            need(verdict['verdict']=='file'and len(verdict['candidates'])==1,'one changed flag')
    need(examine(parse('- -'),'named','01')['verdict']=='outside','out-of-range delivery')
    print('PASS 8 clean or one-flag cases and an unrelated empty delivery')
if __name__=='__main__':test()
