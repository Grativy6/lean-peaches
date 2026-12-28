"""Recheck the cross-links. --seed only creates absent artifacts."""
from arc import *
import compare,copies,ticket,sys,re
stems=folders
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
    need([r['id']for r in records]==["B88","B89","B90","B91","B92","B93","copies","B94","B95"],'records')
    template=(kit/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    trail=[]
    for r in records:
        key=r['id'];b=r['b'];folder=stems[b];base=key.startswith('B')
        tag=f'rows{b}'if base else key
        file='results/'+tag+'.json'
        d=read(here/file)
        need(d['b']==b and d['folder']==folder and d['levels']==[0,3]and d['orders']==['forward','reverse'],key)
        paths=compare.inputs(b)if base else copies.inputs()
        need(d['source']=={f.relative_to(kit).as_posix():sha(f)for f in paths},'source mismatch '+key)
        root='../../../'+folder+'/'if base else'../../'
        inventory={88:'PriceOfTime',89:'WhichEight',90:'ClockFaces',91:'SevenChanges',92:'AllFour',93:'OneFaded',94:'FiftyTwo',95:'ThirdObserver'}
        terms=folder+'/common/'+inventory[b]+'.terms'if base else 'which-clock/inventory.json'
        need((('@@ '+r['law'])if base else '.'+r['law']+'"')in(kit/terms).read_text(encoding='utf8'),terms)
        py='compare.py'if base else'copies.py'
        rs=compare.reader(b).relative_to(kit).as_posix()if base else'which-clock/copies.rs'
        n=d['requests'];c=d['control']
        command='python3 -B '+py+' '+(str(b)+' 'if base else '')+'--check'
        status='Match'
        summary=f"{n} queries · {d['rejected']} expected rejections · two orders and two builds"
        control=f"Flip byte {c['byte']} counting from zero in reply {c['index']} counting from one. The comparator has to locate the altered reply."
        foot='The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.'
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
        intro='The program checks finite cases. Each theorem has its own inputs.'
        lines=['# '+main['run'],'','[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map]('+root+'MAP.md) · [Record](../../'+file+')',
           '','## '+r['question'],'',r['scope'],'','| Reader | Method |','|---|---|',
           '| [Python](../../'+py+') | '+r['python']+' |','| [Rust](../../../'+rs+') | '+r['rust']+' |',
           '','**Shared inputs** · '+r['shared'],'','**'+status+'** · '+summary+'.','',r['why'],'',control,'',
           '**Boundary** · '+r['limits'],'',intro+' See '+r['law']+' in the [statement inventory](../../../'+terms+').','',proof,
           '','From which-clock run '+chr(96)+command+chr(96)+'.','',foot,'',chr(96)+d['digest']+chr(96),'']
        put(name+'md','\n'.join(lines))
        trail.append(dict(id=key,b=b,title=r['title'],question=r['question'],why=r['why'],limits=r['limits'],folder=folder,
                          status=status,law=r['law'],requests=n))
    need(sum(x['requests']for x in trail)==368,'total')
    return trail
def render():
    trail=cards()
    import copies
    clocks={str(i):[list(map(str,t))for t in choose(i)]for i in range(8,16)}
    e=read(here/'results/rows94.json')['details'];th=read(here/'results/rows95.json')['details']
    info=read(here/'results/copies.json')['details']
    need(len(info['patterns'])==30 and info['rows']==18558,'wire counts')
    wins,ellipses,private=compare.evidence(94)
    need(compare.evidence(95)==(wins,ellipses,private),'rival records')
    need(len(e['swaps'])==55 and min(m['different']for m in e['swaps'])==8,'trade')
    need(th['triples']==th['both']+th['only']==109355 and th['both']==25542,'audience')
    payload=dict(trail=trail,clocks=clocks,labels=NAMES,wins=wins,ellipses=ellipses,swaps=e['swaps'],teams=th)
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(kit/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    if '--cards-only' in sys.argv:cards()
    elif '--preview' in sys.argv:sys.stdout.buffer.write(render().encode())
    else:put('index.html',render())
    if '--preview'not in sys.argv:print('PASS nine linked comparison cards and saved results.')
