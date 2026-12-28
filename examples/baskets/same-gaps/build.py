"""Rebuild the cards and the sunflower desk in memory. --seed writes missing files."""
from compare import pack,here,desk,need,sha,sys,inputs,dirs
import census,csv
from gate import csvfile,P
from test_desk import peaks,five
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
    need([r['b']for r in records]==[69,70,'census',71,72,73,74,75],'card IDs')
    template=(desk/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    trail=[]
    for r in records:
        companion=r['b']=='census'
        b=70 if companion else r['b']
        file='results/census.json'if companion else f'results/rows{b}.json'
        folder=dirs[b]
        data=read(here/file)
        need(data['b']==b and data['folder']==folder,'card source')
        py='census.py'if companion else 'compare.py'
        paths=census.files if companion else inputs(b)
        rs='supports.rs'if companion else '../'+paths[-1].relative_to(desk).as_posix()
        module=r['module']
        need(data['source']=={(p.name if companion else p.relative_to(desk).as_posix()):sha(p)for p in paths},'reader drift')
        need(data['orders']==['forward','reverse']and data['levels']==[0,3],'order or build')
        mod=module
        terms=(here if companion else desk/folder/'common')/(mod+'.terms')
        need('@@ '+r['law']+'\n'in terms.read_text(encoding='utf8'),'missing law')
        n=data['requests']
        proof='../../MAP.md'if companion else '../../../'+folder+'/MAP.md'
        main={k:r[k]for k in ('question','scope','python','rust','shared','limits')}
        main.update(run=f"B{b} "+('companion · 'if companion else'· ')+r['title'],date='28 Dec 2026',status='Match',
            digest=data['digest'],finding=f"{n:,} queries · {data['invalid']} invalid",
            breakdown='Two builds · queries in both orders · changed reply located',
            receipt='python3 -B '+py+(''if companion else' '+str(b))+'   ·   '+file)
        key='census' if companion else f'B{b}'
        name=f'cards/{key}/CRAB-APPLES.'
        put(name+'json',json.dumps(main,indent=2,ensure_ascii=False)+'\n')
        page,count=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+small(main),template)
        need(count==1,'missing template')
        put(name+'html',page)
        code=chr(96);c=data['control']
        notes=['# '+main['run'],'','[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map]('+proof+') · [Record](../../'+file+')',
            '','## '+r['question'],'',r['scope'],'',
            '| Reader | Method |','|---|---|','| [Python](../../'+py+') | '+r['python']+' |','| [Rust](../../'+rs+') | '+r['rust']+' |',
            '','**Shared inputs** · '+r['shared'],'','**Match** · '+main['finding']+'. '+main['breakdown']+'.','',r['why'],'',
            'Changing reply '+str(c['index'])+' in memory must identify its position. A sample from that request is '+code+str(c['answer'])+code+'.','',
            '**Boundary** · '+r['limits'],'','Find '+r['law']+' in ['+mod+'](../../'+terms.relative_to(here if companion else desk).as_posix()+')' if companion else 'Find '+r['law']+' in the [paired statements](../../../'+folder+'/common/'+mod+'.terms).',
            '','[File reader](../../gate.py) · [Formal replay](../../results/joint.txt) · [Additional controls](../../ENGINEERING.md)' if companion else '[Original replay](../../results/original'+str(b)+'.txt) · [Earlier check](../../../'+folder+'/check.py)',
            '','With your shell in same-gaps, run '+code+main['receipt'].split('   ·')[0]+code+'.','',
            'SHA-256 covers each field header, four-byte index rows and 13-byte answers in order. See census.py.' if companion else 'SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.','',code+data['digest']+code,'']
        put(name+'md','\n'.join(notes))
        trail.append(dict(id=key,b=b,title=r['title'],question=r['question'],why=r['why'],limits=r['limits'],folder=folder,law=r['law'],requests=n))
    need(sum(r['requests']for r in trail)==578867,'count')
    return trail
def render():
    trail=cards()
    record=read(here/'results/census.json')['details']
    with csvfile.open(encoding='utf8')as f:source=[[int(t['left']),int(t['right'])]for t in csv.DictReader(f)]
    need(sorted(sorted([1,k,4,24])for k in peaks)==record['field']['atOne'],'peaks')
    need(record['field']['states']==dict(equal=23,zero=380113,large=174901,small=2808),'census')
    payload=dict(trail=trail,P=P,source=source,sha=sha(csvfile),peaks=peaks,five=five,counts=record['field'],motion=read(here/'results/rows74.json')['details'])
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(desk/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    if '--cards-only' in sys.argv:cards()
    elif '--preview' in sys.argv:sys.stdout.buffer.write(render().encode())
    else:put('index.html',render())
    if '--preview'not in sys.argv:print('PASS eight linked comparison cards and saved results.')
