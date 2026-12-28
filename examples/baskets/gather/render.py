"""Generate the cards and the offline study from one local record.
Only the --seed switch can create missing files. Never replace an existing edition."""
import sys,json,hashlib,re
from pathlib import Path
def need(c,t):
    if not c:raise ValueError(t)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def data(p):return json.loads(p.read_bytes())
def compact(x):
    return json.dumps(x,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
def put(p,s):
    if '--seed'in sys.argv and not p.exists():
        p.parent.mkdir(exist_ok=True,parents=True)
        with p.open('x',encoding='utf8',newline='\n')as f:f.write(s)
    need(p.read_bytes()==s.encode(),p)
def template(kit,t,payload):
    skin=(kit/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(t.count(k)==1 for k in ('@@DATA@@','@@SEAL@@','@@STYLE@@')),'missing fields')
    return t.replace('@@DATA@@',compact(payload)).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>').replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0])
def study(here,values):
    kit=here.parent
    cards=data(here/'cards.json')
    template_card=(kit/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    names=[]
    for spec in cards:
        parts=spec['card'];k=spec['name'];names.append(k)
        path=here/'cards'/k
        filename='results/'+spec['record']
        log=data(here/filename)
        need(log['study']==spec['study'] and log['levels']==[0,3] and log['orders']==['forward','reverse'],'wrong test')
        for ref,hash_ in log['source'].items():
            refpath=kit/ref if ref.startswith(here.name+'/') else kit.parent.parent/ref if ref.startswith(('receipt-archives/','work/'))else kit.parent/ref
            need(sha(refpath)==hash_,ref)
        packed=json.dumps(log['replies'],sort_keys=True,separators=(',',':')).encode()
        need(log['digest']==hashlib.sha256(packed).hexdigest(),'result digest')
        need(log['requests']==len(log['replies']) and log['answers']==sum(x[2]for x in log['replies'])
              and log['rejected']==sum(x[1]==2 for x in log['replies']),'coverage')
        c=log['control']
        need(len(set(c['before']))==2 and max(c['positions'])<log['replies'][c['request']][2],'weak control')
        cmd='python3 -B '+spec['python']+' --check'
        parts.update(digest=log['digest'],date='28 Dec 2026',status='Match',
            receipt=cmd+' · '+filename,
            breakdown=f"{log['requests']:,} requests · {log['rejected']} rejections · two orders at each of two compiler settings")
        put(path/'CRAB-APPLES.json',json.dumps(parts,ensure_ascii=False,indent=2)+'\n')
        text,n=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda t:t[1]+compact(parts),template_card)
        need(n==1,'editor template')
        put(path/'CRAB-APPLES.html',text)
        lines=['# '+parts['run'],'','[Try it](../../index.html'+spec.get('anchor','')+') · [Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Report](../../'+filename+') · [Proof map](../../MAP.md)','',
           '## '+parts['question'],'',parts['scope'],'','- [Python](../../'+spec['python'].split()[0]+') · '+parts['python'],
           '- [Rust](../../'+spec['rust']+') · '+parts['rust'],'','**Shared inputs** · '+parts['shared'],'',
           '**Match** · '+parts['finding'],'',parts['breakdown']+'.','',
           f"The driver exchanges response bytes {c['positions'][0]} and {c['positions'][1]} for request {c['request']}, counting from zero. The totals survive. Both changed positions must be found.",'',
           '**Boundary** · '+parts['limits'],'',spec['note'],'','Run '+chr(96)+cmd+chr(96)+' in this study folder. The digest covers the ordered list of request hash, exit status, length and output hash.','',chr(96)+parts['digest']+chr(96),'']
        put(path/'CRAB-APPLES.md','\n'.join(lines))
    need(len(names)==len(set(names)),'duplicate card')
    if '--cards-only'not in sys.argv:
        body=template(kit,(here/'desk.html.in').read_text(encoding='utf8'),values)
        put(here/'index.html',body)
    print('PASS',len(cards),'cards with exact report, query and source references')
