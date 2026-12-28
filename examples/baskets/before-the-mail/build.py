"""Check the saved cards and build the page in memory. --seed writes only absent files."""
from compare import pack,here,desk,need,sha,sys,common,directories
import routes,tally
from post import alphabet,examine,DOOR,parse,compare_report
from test_post import filename
from observations import captured
import json,re
def read(p):return json.loads(p.read_bytes())
def small(obj):
    return json.dumps(obj,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
def put(path,body):
    p=here/path
    if '--seed' in sys.argv and not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True)
        with p.open('x',encoding='utf8',newline='\n')as f:f.write(body)
    need(p.read_text(encoding='utf8')==body,'different output '+path)
def cards():
    records=read(here/'cards.json')
    need([r['b']for r in records]==[57,63,64,65,66,67,68],'card IDs')
    template=(desk/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    trail=[]
    for r in records:
        companion=r['b']==57
        b=57 if companion else r['b']
        file='results/routes.json'if companion else f'results/rows{b}.json'
        folder='without-drawers'if companion else directories[b]
        data=read(here/file)
        need(data['b']==b and data['folder']==folder,'card source')
        py='routes.py'if companion else 'tally.py'if b==67 else'compare.py'
        paths=routes.files if companion else tally.files if b==67 else common(b)
        rs='mail.rs'if companion else 'tally.rs.in'if b==67 else 'groups.rs'if b==68 else '../'+paths[-1].relative_to(desk).as_posix()
        module='TwoStamps'if companion else next((desk/folder/'lean').glob('*.lean')).stem
        need(data['source']=={p.name:sha(p)for p in paths},'reader drift')
        need(data['orders']==['forward','reverse']and data['levels']==[0,3],'order or build')
        mod=module
        terms=(here if companion else desk/folder/'common')/(mod+'.terms')
        need('@@ '+r['law']+'\n'in terms.read_text(encoding='utf8'),'missing law')
        n=data['requests']
        proof='../../MAP.md'if companion else '../../../'+folder+'/MAP.md'
        main={k:r[k]for k in ('question','scope','python','rust','shared','limits')}
        main.update(run=f"B{b} "+('companion · 'if companion else'· ')+r['title'],date='28 Dec 2026',status='Match',
            digest=data['digest'],finding=f'{n:,} placements'if b==67 else f"{n:,} queries · {data['invalid']} invalid",
            breakdown='Two builds · queries in both orders · changed reply located',
            receipt='python3 -B '+py+(''if b in [57,67]else' '+str(b))+'   ·   '+file)
        name=f'cards/B{b}/CRAB-APPLES.'
        put(name+'json',json.dumps(main,indent=2,ensure_ascii=False)+'\n')
        page,count=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+small(main),template)
        need(count==1,'missing template')
        put(name+'html',page)
        code=chr(96);c=data['control']
        notes=['# '+main['run'],'','[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map]('+proof+') · [Record](../../'+file+')',
            '','## '+r['question'],'',r['scope'],'',
            '| Reader | Method |','|---|---|','| [Python](../../'+py+') | '+r['python']+' |','| [Rust](../../'+rs+') | '+r['rust']+' |',
            '','**Shared inputs** · '+r['shared'],'','**Match** · '+main['finding']+'. '+main['breakdown']+'.','',r['why'],'',
            'Changing reply '+str(c['index'])+' in memory must identify its position. The original answer is '+code+c['answer']+code+'.','',
            '**Boundary** · '+r['limits'],'','Find '+r['law']+' in ['+mod+'](../../'+terms.relative_to(here if companion else desk).as_posix()+')' if companion else 'Find '+r['law']+' in the [paired statements](../../../'+folder+'/common/'+mod+'.terms).',
            '','[File reader](../../post.py) · [Formal replay](../../results/cross.txt) · [Additional controls](../../ENGINEERING.md)' if companion else '[Original replay](../../results/original'+str(b)+'.txt) · [Earlier check](../../../'+folder+'/check.py)',
            '','With your shell in before-the-mail, run '+code+main['receipt'].split('   ·')[0]+code+'.','',
            'SHA-256 covers two little-endian 112-bit masks per plan in increasing order.' if b==67 else 'SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.','',code+data['digest']+code,'']
        put(name+'md','\n'.join(notes))
        trail.append(dict(id=r["b"],b=b,title=r['title'],question=r['question'],why=r['why'],limits=r['limits'],folder=folder,law=r['law'],requests=n))
    need(sum(r['requests']for r in trail)==1211182,'count')
    return trail
def render():
    trail=cards()
    examples={}
    for m,f in alphabet():
        doc=examine(parse(DOOR),m,f)
        compare_report(here/'examples'/filename(m,f),doc)
        examples[m+f]=doc
    record=read(here/'results/routes.json')
    need(pack(list(examples.values()))==pack(record['details']['door']),'stored cases changed')
    payload=dict(trail=trail,cases=examples,profiles=captured(),graph=record['details']['graph'])
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(desk/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    if '--cards-only' in sys.argv:cards()
    elif '--preview' in sys.argv:sys.stdout.buffer.write(render().encode())
    else:put('index.html',render())
    if '--preview'not in sys.argv:print('PASS seven linked comparison cards and saved results.')
