"""Check or seed this finite edition. Existing files are never replaced."""
from compare import *
import which,carry,re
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
    need([r['id']for r in records]==['B76','B77','B78','kept','B79','B80','which','B81','B82'],'records')
    template=(kit/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    trail=[]
    for r in records:
        key=r['id'];b=r['b'];folder=folders[b];runner=b if key.startswith('B')else 0
        lab=key if not runner else label(b)
        file='results/'+lab+'.json'
        d=read(here/file)
        need(d['b']==b and d['folder']==folder and d['levels']==[0,3]and d['orders']==['forward','reverse'],key)
        paths=which.sources() if key=='which'else files(runner)
        need(d['source']=={p.relative_to(kit).as_posix():sha(p)for p in paths},'source mismatch '+key)
        root='../../../'+folder+'/'if key!='kept'else'../../'
        terms=folder+'/common/'+r['module']+'.terms' if key!='kept'else 'one-more-digit/'+r['module']+'.terms'
        need(r['law']in (kit/terms).read_text().splitlines()or '@@ '+r['law']in (kit/terms).read_text().splitlines(),terms)
        py='which.py'if key=='which'else'compare.py'
        rs=next(reader(runner if key!='which'else 80).glob('*.rs')).relative_to(kit).as_posix()
        n=d['requests'];c=d['control']
        command='python3 -B '+py+(' --check'if key=='which'else' '+str(runner)+' --check')
        status='Match'
        if key=='which':
            events=d['details']['events']
            need(d['digest']==digest(pack(events).encode()),'event digest')
            faulty=[e for e in events if e['observed']!=e['source']]
            need(len(events)==36 and len(faulty)==d['details']['mismatch']==4 and all(e['policy']=='shared'and e['fresh']and e['sameAsFirst']and e['step']==1 for e in faulty),'switches')
            status='Differ';summary='36 builds · 108 probes · 4 wrong readers with shared target'
            control='Flip one observed label in the isolated control and locate the change.'
            foot='The digest identifies the compact, sorted JSON event list. Binary references are recorded separately. A replay can differ on another host.'
        else:
            summary=f"{n:,} requests · {d['invalid']} invalid · both orders and two builds"
            control='Change the first character of reply '+str(c['index'])+' and require the checker to identify that position. The correct first line is '+chr(96)+str(c['answer'])+chr(96)+'.'
            foot='SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.'
        main={k:r[k]for k in ('question','scope','python','rust','shared','limits','finding')}
        main.update(run=f'B{b} '+('companion 'if not runner else'')+'· '+r['title'],date='28 Dec 2026',
            status=status,breakdown=summary,digest=d['digest'],receipt=command+'   ·   '+file)
        name=f'cards/{key}/CRAB-APPLES.'
        put(name+'json',json.dumps(main,indent=2,ensure_ascii=False)+'\n')
        page,count=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+small(main),template)
        need(count==1,'template')
        put(name+'html',page)
        proof='[Check the recorded builds](../../ENGINEERING.md) · [Observed switches](../../results/which.json)' if key=='which'else ('[Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) · [Middle choices](../../results/middle.txt)' if key=='kept'else f'[Original replay](../../results/original{b}.txt)')
        intro='The software observation has a different scope from the geometry theorem in B80.' if key=='which'else 'The experiment and theorem have separate evidence.'
        lines=['# '+main['run'],'','[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map]('+root+'MAP.md) · [Record](../../'+file+')',
           '','## '+r['question'],'',r['scope'],'','| Reader | Method |','|---|---|',
           '| [Python](../../'+py+') | '+r['python']+' |','| [Rust](../../../'+rs+') | '+r['rust']+' |',
           '','**Shared inputs** · '+r['shared'],'','**'+status+'** · '+summary+'.','',r['why'],'',control,'',
           '**Boundary** · '+r['limits'],'',intro+' See '+r['law']+' in the [statement inventory](../../../'+terms+').','',proof,
           '','From one-more-digit run '+chr(96)+command+chr(96)+'.','',foot,'',chr(96)+d['digest']+chr(96),'']
        put(name+'md','\n'.join(lines))
        trail.append(dict(id=key,b=b,title=r['title'],question=r['question'],why=r['why'],limits=r['limits'],folder=folder,
                          status=status,law=r['law'],requests=n))
    need(sum(x['requests']for x in trail)==761,'total')
    return trail
def render():
    trail=cards()
    plans=read(here/'results/kept.json')['details']['transitions']
    for t in plans:
        a,b=t['before'],t['after']
        f,m,o=carry.setup(a,b)
        need(m==t['active'],'wall mask')
        t.update(f=f,o=o,times=clocks[a])
    snapshots=read(here/'results/which.json')['details']
    payload=dict(trail=trail,plans=plans,events=snapshots['events'],logs=snapshots['logs'],versions=snapshots['versions'])
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(kit/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    if '--cards-only' in sys.argv:cards()
    elif '--preview' in sys.argv:sys.stdout.buffer.write(render().encode())
    else:put('index.html',render())
    if '--preview'not in sys.argv:print('PASS nine linked comparison cards and saved results.')
