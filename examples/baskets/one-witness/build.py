"""Recheck the cross-links. --seed only creates absent artifacts."""
from grid import *
import contrast,compare,voices,ticket,sys,re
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
    need([r['id']for r in records]==['B83','mixed','B84','B85','plans','B86','B87'],'records')
    template=(kit/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    trail=[]
    for r in records:
        key=r['id'];b=r['b'];folder=stems[b];base=key.startswith('B')
        tag=f'rows{b}'if base else key
        file='results/'+tag+'.json'
        d=read(here/file)
        need(d['b']==b and d['folder']==folder and d['levels']==[0,3]and d['orders']==['forward','reverse'],key)
        paths=compare.inputs(b)if base else voices.inputs()
        need(d['source']=={f.relative_to(kit).as_posix():sha(f)for f in paths},'source mismatch '+key)
        root='../../../'+folder+'/'if base else'../../'
        inventory={83:'EverySquare',84:'SamePoint',85:'OneMotion',86:'FiveOrMore',87:'SixthPoint'}
        terms=folder+'/common/'+inventory[b]+'.terms'if base else 'one-witness/'+('inventory.json'if key=='plans'else'mix/inventory.json')
        need((('@@ '+r['law'])if base else '.'+r['law']+'"')in(kit/terms).read_text(encoding='utf8'),terms)
        py='compare.py'if base else'voices.py'
        rs=compare.reader(b).relative_to(kit).as_posix()if base else'one-witness/voices.rs'
        n=d['requests'];c=d['control']
        command='python3 -B '+py+' '+(str(b)if base else key)+' --check'
        status='Match'
        summary=f"{n} queries · {d['rejected']} expected rejections · two orders and two builds"
        control=f"Flip byte {c['byte']} counting from zero in reply {c['index']} counting from one. The comparator has to locate the altered reply."
        foot='The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.'
        main={k:r[k]for k in ('question','scope','python','rust','shared','limits','finding')}
        main.update(run=f'B{b} '+(''if base else'companion ')+'· '+r['title'],date='28 Dec 2026',
            status=status,breakdown=summary,digest=d['digest'],receipt=command+'   ·   '+file)
        name=f'cards/{key}/CRAB-APPLES.'
        put(name+'json',json.dumps(main,indent=2,ensure_ascii=False)+'\n')
        page,count=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+small(main),template)
        need(count==1,'template')
        put(name+'html',page)
        proof=(f'[Earlier programs](../../results/program{b}.txt) · [Integer and Rocq](../../results/paired{b}.txt) · [Lean real geometry](../../results/real{b}.txt)' if base else
               '[Full comparison](../../MAP.md) · [Handoff](../../ENGINEERING.md)')
        if b==87:proof+=' · [Sharp 720](../../results/counts.txt)'
        intro='The program checks finite cases. Each theorem has its own inputs.'
        lines=['# '+main['run'],'','[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map]('+root+'MAP.md) · [Record](../../'+file+')',
           '','## '+r['question'],'',r['scope'],'','| Reader | Method |','|---|---|',
           '| [Python](../../'+py+') | '+r['python']+' |','| [Rust](../../../'+rs+') | '+r['rust']+' |',
           '','**Shared inputs** · '+r['shared'],'','**'+status+'** · '+summary+'.','',r['why'],'',control,'',
           '**Boundary** · '+r['limits'],'',intro+' See '+r['law']+' in the [statement inventory](../../../'+terms+').','',proof,
           '','From one-witness run '+chr(96)+command+chr(96)+'.','',foot,'',chr(96)+d['digest']+chr(96),'']
        put(name+'md','\n'.join(lines))
        trail.append(dict(id=key,b=b,title=r['title'],question=r['question'],why=r['why'],limits=r['limits'],folder=folder,
                          status=status,law=r['law'],requests=n))
    need(sum(x['requests']for x in trail)==391,'total')
    return trail
def render():
    trail=cards()
    contours=read(here/'results/plans.json')['details']
    duel=read(here/'results/mixed.json')['details']
    rank=read(here/'results/rows87.json')['details']
    need([u[:2]for u in contours['rows'][1]['swaps']]==ticket.editions,'ordered conflicts')
    need(duel['rows'][1]['defects']==[[5,6]],'wrong grid')
    payload=dict(trail=trail,events=contours,mixed=duel,stencils=rank['sets'],
        coefficients={n:list(map(str,r))for n,r in {'arc':H,**ticket.curves}.items()})
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(kit/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    if '--cards-only' in sys.argv:cards()
    elif '--preview' in sys.argv:sys.stdout.buffer.write(render().encode())
    else:put('index.html',render())
    if '--preview'not in sys.argv:print('PASS seven linked comparison cards and saved results.')
