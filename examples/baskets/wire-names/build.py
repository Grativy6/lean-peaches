"""Build or compare the local guide. --seed only creates missing files."""
from trials import *
from wirecheck import base
def small(obj):
    return json.dumps(obj,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
def put(path,body):
    p=here/path
    if '--seed' in sys.argv and not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True)
        with p.open('x',encoding='utf8',newline='\n')as f:f.write(body)
    need(p.read_text(encoding='utf8')==body,'different output '+path)
def cards():
    history=read(here/'results/drift.json')
    valid=read(here/'results/survey.json')
    for r in [history,valid]:
        for f,v in r['source'].items():
            p=(here.parent/f)if '/'in f else (here/f if (here/f).is_file()else base/'examples'/f)
            if not p.is_file():
                need(f=='Layouts.v'or f=='Layouts.lean',f)
                p=base/('rocq'if f.endswith('.v')else'lean')/f
            need(sha(p.read_bytes())==v,f)
    for size in ('4','5'):
        need(history['bySize'][size]['after']=={k:v for k,v in valid['details'][size].items()if k!='examples'},'reference bytes')
    example=history['bySize']['5']['first']['any']
    need(example['rows']==specs['sample']and (example['original'],example['correct'])==(3,2),'first difference')
    need(history['bySize']['5']['total']==2337 and history['bySize']['5']['decisions']==0 and
         valid['details']['5']['unlabelled']==481817 and valid['details']['4']['indexed']==9009,'summary')
    template=(here.parent/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    allcards=read(here/'cards.json')
    for r,log,status in zip(allcards,[history,valid],['Differ','Match'],strict=True):
        k=r.pop('id')
        need(r['status']==status,k)
        r['digest']=log['digest']
        root='cards/'+k+'/CRAB-APPLES.'
        put(root+'json',json.dumps(r,indent=2,ensure_ascii=False)+'\n')
        s,n=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+small(r),template)
        need(n==1,k)
        put(root+'html',s)
        logpath='results/drift.json' if k=='cycle'else 'results/survey.json'
        py='survey.py' if k=='cycle'else 'wirecheck.py'
        put(root+'md','\n'.join(['# '+r['run'],'','[Desk](../../index.html) · [Card]('+ 'CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Proofs](../../MAP.md) · [Evidence](../../'+logpath+')','',
            '## '+r['question'],'',r['scope'],'','**'+status+'** · '+r['finding'],'',r['breakdown'],'',
            '- [Python](../../'+py+') · '+r['python'],'- [Rust](../../wires.rs) · '+r['rust'],'',
            '**Shared assumptions** · '+r['shared'],'',r['limits'],'','From the wire-names folder, run '+chr(96)+r['receipt'].split('   ')[0]+chr(96)+'.','',
            'The [map](../../MAP.md) describes the recorded digest.','',chr(96)+r['digest']+chr(96),'']))
    return dict(plans=specs,plug=cable,example=example,stats=valid['details'])
def render(payload):
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(here.parent/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    return template.replace('@@ROWS@@',small(payload)).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
if __name__=='__main__':
    data=cards()
    if '--cards-only'not in sys.argv:put('index.html',render(data))
    print('PASS survey, negative control and two comparison cards')
