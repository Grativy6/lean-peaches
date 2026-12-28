"""Rebuild in memory and compare by default. --seed only creates missing outputs."""
from transport import desk,here,need,sha,sys
from invoices import paths as dirs,rust as sources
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
    need([r['b']for r in records]==[22,*dirs],'card IDs')
    template=(desk/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    trail=[]
    for r in records:
        b=r['b'];is22=b==22
        file=f'results/rows{b}.json';data=read(here/file)
        folder='below-the-roof'if is22 else dirs[b]
        need(data['b']==b and data['folder']==folder,'basket mismatch')
        py='panel_check.py' if is22 else 'invoices.py'
        rs='panels.rs' if is22 else '../'+folder+'/rust/'+sources[b]+'.rs'
        paths=[here/py,here/rs,here/'transport.py',desk/'quiet-line/compare.py']
        paths.append(desk/'one-step-away/readers.py')
        if is22:paths.extend([here/'field.py',desk/'one-step-away/Seven.lean',desk/'one-step-away/Seven.v'])
        need(data['source']=={p.name:sha(p)for p in paths},'reader drift')
        need(data['orders']==['forward','reverse']and data['levels']==[0,3],'order or build')
        mod='Calibration'if is22 else next((desk/folder/'lean').glob('*.lean')).stem
        terms=(here if is22 else desk/folder/'common')/(mod+'.terms')
        need('@@ '+r['law']+'\n'in terms.read_text(encoding='utf8'),'missing law')
        n=data['requests']
        proof='../../MAP.md'if is22 else '../../../'+folder+'/MAP.md'
        main={k:r[k]for k in ('question','scope','python','rust','shared','limits')}
        main.update(run=f"B{b} "+('companion · 'if is22 else'· ')+r['title'],date='27 Dec 2026',status='Match',
            digest=data['digest'],finding=f'{n:,} queries'+(' · pairing counts through 14 endpoints'if is22 else f" · {data['invalid']} invalid"),
            breakdown='Two builds · queries in both orders · changed reply located',
            receipt='python3 -B '+py+(''if is22 else' '+str(b))+'   ·   '+file)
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
            '**Boundary** · '+r['limits'],'','Find '+r['law']+' in ['+mod+'](../../'+terms.relative_to(here if is22 else desk).as_posix()+')' if is22 else 'Find '+r['law']+' in the [paired statements](../../../'+folder+'/common/'+mod+'.terms).',
            '','[Suite checker](../../field.py) · [Formal replay](../../results/all-proofs.txt) · [Additional controls](../../ENGINEERING.md)' if is22 else '[Original replay](../../results/original'+str(b)+'.txt) · [Earlier check](../../../'+folder+'/check.py)',
            '','From the where-to-cut folder, run '+code+main['receipt'].split('   ·')[0]+code+'.','',
            'SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.'+(' Histogram requests come first, followed by the lengths, payloads and controls.'if is22 else''),'',code+data['digest']+code,'']
        put(name+'md','\n'.join(notes))
        trail.append(dict(b=b,title=r['title'],question=r['question'],why=r['why'],limits=r['limits'],folder=folder,law=r['law'],requests=n))
    need(sum(r['requests']for r in trail)==146983,'totals')
    return trail
def render():
    trail=cards()
    rec=read(here/'results/rows22.json')
    demo=read(here/'examples/seven.json')
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(desk/'comparisons/desk.html.in').read_text(encoding='utf8')
    payload=dict(trail=trail,hist=rec['histogram'],tray=read(desk/'one-step-away/examples/balanced.json')['rows'][:15])
    need(payload['tray']==demo['tests'][0][:15] and sum(rec['histogram'][-1])==135135,'layout identity')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    if '--cards-only' in sys.argv:cards()
    elif '--preview' in sys.argv:sys.stdout.buffer.write(render().encode())
    else:put('index.html',render())
    if '--preview'not in sys.argv:print('PASS nine linked comparison cards and saved results.')
