"""Rebuild in memory and compare by default. --seed only creates missing outputs."""
from transport import desk,here,need,sha,sys
import changes,counts
from scope import explain
dirs={22:'below-the-roof',26:'two-dates-at-a-time',**changes.dirs,**counts.dirs}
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
    need([r['b']for r in records]==list(dirs),'card IDs')
    template=(desk/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    trail=[]
    for r in records:
        b=r['b'];companion=b<45
        file=f'results/rows{b}.json';data=read(here/file)
        folder=dirs[b]
        need(data['b']==b and data['folder']==folder,'basket mismatch')
        if b==22:
            py='cross_check.py';rs='cross.rs'
            add=[here/'scope.py',desk/'price-of-a-call/reader.py',desk/'price-of-a-call/examples/eight.json',
                desk/'price-of-a-call/examples/seven.json',desk/'where-to-cut/field.py']
        elif b==26:
            py='scope_check.py';rs='switch.rs'
            add=[here/'scope.py',desk/'where-to-cut/field.py',desk/'where-to-cut/examples/seven.json']
        else:
            driver=changes if b<51 else counts
            py=driver.__name__+'.py'
            rs='../'+driver.src(b).relative_to(desk).as_posix()
            add=changes.extra(b) if b<51 else counts.files(b)
        paths=[here/py,here/rs,here/'transport.py',desk/'quiet-line/compare.py',desk/'one-step-away/readers.py',*add]
        need(data['source']=={p.name:sha(p)for p in paths},'reader drift')
        need(data['orders']==['forward','reverse']and data['levels']==[0,3],'order or build')
        mod=('Double' if b==22 else 'Links')if companion else next((desk/folder/'lean').glob('*.lean')).stem
        terms=(here if companion else desk/folder/'common')/(mod+'.terms')
        need('@@ '+r['law']+'\n'in terms.read_text(encoding='utf8'),'missing law')
        n=data['requests']
        proof='../../MAP.md'if companion else '../../../'+folder+'/MAP.md'
        main={k:r[k]for k in ('question','scope','python','rust','shared','limits')}
        main.update(run=f"B{b} "+('companion · 'if companion else'· ')+r['title'],date='27 Dec 2026',status='Match',
            digest=data['digest'],finding=f'{n:,} queries'+(' · 824 single-call omissions'if b==22 else f" · {data['invalid']} invalid"),
            breakdown='Two builds · queries in both orders · changed reply located',
            receipt='python3 -B '+py+(''if companion else' '+str(b))+'   ·   '+file)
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
            '','[Scope reader](../../scope.py) · [Formal replay](../../results/proof.txt) · [Additional controls](../../ENGINEERING.md)' if companion else '[Original replay](../../results/original'+str(b)+'.txt) · [Earlier check](../../../'+folder+'/check.py)',
            '','With your shell in the-hidden-switch, run '+code+main['receipt'].split('   ·')[0]+code+'.','',
            'SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.'+(' The coverage card compares normalized code sets and reports the raw wire digest separately.'if b==49 else''),'',code+data['digest']+code,'']
        put(name+'md','\n'.join(notes))
        trail.append(dict(b=b,title=r['title'],question=r['question'],why=r['why'],limits=r['limits'],folder=folder,law=r['law'],requests=n))
    need(sum(r['requests']for r in trail)==120743,'totals')
    return trail
def render():
    trail=cards()
    rec=read(here/'results/rows26.json')
    examples={name:read(here/'examples'/(name+'.json')) for name in rec['details']['fixtures']}
    need({k:explain(v)for k,v in examples.items()}==rec['details']['fixtures'],'supply drift')
    alarms=[[int(x[1])for x in changes.records(p)]for p in changes.extra(50)]
    ledger=[r[1:]for r in counts.read(counts.files(55)[0])if r[0]=='words'][2]
    need(ledger==[format(i,'06b')for i in range(10)],'ledger')
    payload=dict(trail=trail,cases=examples,program=read(here/'results/rows22.json')['summary'],alarms=alarms,ledger=ledger)
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(desk/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    if '--cards-only' in sys.argv:cards()
    elif '--preview' in sys.argv:sys.stdout.buffer.write(render().encode())
    else:put('index.html',render())
    if '--preview'not in sys.argv:print('PASS fourteen linked comparison cards and saved results.')
