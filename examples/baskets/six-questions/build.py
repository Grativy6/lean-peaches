"""Generate or compare the local exhibit and two take-away cards. Default is read only."""
import re,json,sys
from pathlib import Path
from hashlib import sha256
from atlas import here,old,need,records,audit,serialize,play
desk=here.parent
def small(data):
    return json.dumps(data,separators=(',',':'),ensure_ascii=False).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
def put(name,content):
    p=here/name
    if '--seed'in sys.argv and not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True)
        with p.open('x',encoding='utf8',newline='\n')as f:f.write(content)
    need(p.read_text(encoding='utf8')==content,'mismatch '+name)
def cards():
    template=(desk/'crab-apples/Crab-Apples.html').read_text()
    log=(here/'results/readers.txt').read_text()
    for data in json.loads((here/'cards.json').read_bytes()):
        id='B'+str(data['b'])
        prefix='cards/'+id+'/CRAB-APPLES.'
        key=data['key']
        digest=re.search('(?m)^'+key+r' (?:55684 )?([0-9a-f]{64})$',log)[1]
        details={k:v for k,v in data.items()if k not in ('b','key','ref','src','test','extra')}
        details.update(date='27 Dec 2026',digest=digest)
        text,n=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+small(details),template)
        need(n==1 and log.count('PASS Rust')==2,'results')
        put(prefix+'json',json.dumps(details,indent=2,ensure_ascii=False)+'\n')
        put(prefix+'html',text)
        ref=data['ref']
        put(prefix+'md','\n'.join(['# '+details['run'],'','[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Proof map](../../MAP.md) · [Original](../../../'+ref+'/MAP.md)',
          '','## '+data['question'],'',data['scope'],'',
          '| Reader | How it works |','| --- | --- |',
          '| [Python](../../'+('atlas.py'if id=='B12'else'compare.py')+') | '+data['python']+' |',
          '| [Rust]('+data['src']+') | '+data['rust']+' |','',
          '**Shared inputs** · '+data['shared'],'',
          '**Match** · '+data['finding']+'. '+data['breakdown']+'.','',data['extra'],'',data['test'],'',
          '**Scope** · '+data['limits'],'',
          'From the six-questions folder, use '+chr(96)+'python3 -B compare.py'+chr(96)+'. [Execution record](../../results/readers.txt).','',
          'SHA-256 '+chr(96)+digest+chr(96),'']))
def page():
    rows=records()
    n=audit(rows)
    frozen=json.loads((here/'results/plans.json').read_bytes())
    need(frozen['original']==n+1 and frozen['partitions']==rows,'plans')
    need(serialize(rows)==(here/'results/tiles.txt').read_bytes(),'tiles')
    need(frozen['displayed']==json.loads((old/'common/tree.json').read_bytes()),'display')
    logs=(here/'results/readers.txt').read_text()
    for q in ['tiles.txt','releases.jsonl']:
        need(sha256((here/'results'/q).read_bytes()).hexdigest()in logs,q)
    text=(here/'desk.html.in').read_text()
    skin=(desk/'comparisons/desk.html.in').read_text()
    need(text.count('@@ROWS@@')==text.count('@@STYLE@@')==text.count('@@SEAL@@')==1,'fields')
    put('index.html',text.replace('@@ROWS@@',small(frozen)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>'))
    print('PASS exhibits, two cards and both stream pins')
if __name__=='__main__':
    cards()
    if '--cards-only'not in sys.argv:page()
