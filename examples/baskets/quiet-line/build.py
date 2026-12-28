"""Assemble the study, printable cards and audit index. Creation is exclusive with --seed."""
from pathlib import Path
import json,hashlib,sys,re
from compare import dirs,sources,desk,here,sha,need
from receipt import make,verify
def small(x):
    return json.dumps(x,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
def put(path,body):
    p=here/path
    if '--seed'in sys.argv and not p.exists():
        p.parent.mkdir(parents=True,exist_ok=True)
        with p.open('x',encoding='utf8',newline='\n')as f:f.write(body)
    need(p.read_text(encoding='utf8')==body,'different output '+path)

def cards():
    data=json.loads((here/'cards.json').read_bytes())
    need([x['b']for x in data]==list(dirs),'study order')
    template=(desk/'crab-apples/Crab-Apples.html').read_text()
    out=[];count=0
    for x in data:
        b=x['b'];src=desk/dirs[b]
        file='results/rows'+str(b)+'.json'
        r=json.loads((here/file).read_bytes());n=r['requests'];count+=n
        need((r['b'],r['folder'])==(b,dirs[b]),'identity')
        need(r['source']=={p.name:sha(p) for p in (src/'rust').glob('*.rs')} and r['python']==sha(src/'check.py'),'drift')
        need(r['orders']==['forward','reverse'] and r['levels']==[0,3],'coverage')
        mod=next((src/'lean').glob('*.lean')).stem
        need('@@ '+x['law']+'\n' in (src/'common'/(mod+'.terms')).read_text(),'missing law')
        main={k:x[k]for k in ('question','scope','python','rust','shared','limits')}
        main.update(run=f"B{b} · "+x['title'],date='27 Dec 2026',status='Match',digest=r['digest'],
            finding=f"{n:,} rows · {r['unique']:,} distinct requests",
            breakdown='Two builds · both orders · one changed reply located',
            receipt=f'python3 -B compare.py {b}   ·   '+file)
        c=r['control']
        sample=('Row '+str(c['index'])+' checks '+chr(96)+c['request']+chr(96)+'. Changing this response in memory must identify that row. [Expected response](../../'+file+').')
        attach(b,main,template,src.name,mod,x['law'],x['why'],sample,'compare.py',src.name+'/rust/'+sources[b]+'.rs',file)
        out.append([b,x['title'],x['question'],x['why'],x['law'],src.name,n,x['limits']])
    need(count==730135,'row sum')
    log=(here/'results/bench.txt').read_text()
    digest=re.search(r'(?m)^ROWS 499342 ([0-9a-f]{64})$',log)[1]
    custom=dict(run='B18 companion · The quiet line',question='How much must wait when two desks fill the blanks?',date='27 Dec 2026',
      scope='All locally bounded partial tables through three receipts. Selected table pairs, six five-receipt ledgers, 17-receipt controls and bad inputs.',
      python='Enumerate complete policies, delayed subsets, candidate grant pairs and possible interim ceilings.',
      rust='Calculate directed distances and interval endpoints from the supplied rows. Read each query in isolation.',
      shared='Same receipt identities, integer caps, query order, permanent retirement and delay model. Both use cumulative grants.',
      status='Match',finding='499,342 replies agree',breakdown='Two builds · both orders · changed hold at row 493,818',
      limits='The formulas have paired proofs. The program comparison is finite. No implementation of a retirement or changeover barrier was tested.',
      receipt='python3 -B bench.py   ·   results/bench.txt',digest=digest)
    attach(0,custom,template,'missing-row','QuietLine','TradeLaw','The width on a view equals the worst possible excess of independently reconstructed ceilings. An interim rule can cover the width with two directional exposure bounds and the units it withholds.',
           'The additional [two-source check](../../results/receipts.txt) compared 25,438 full and reduced intervals. The [closed reductions](../../results/grid-review.txt) bind concrete program values to the theorem vocabulary.','bench.py','quiet-line/reader.rs','results/bench.txt')
    return out

def attach(b,data,template,folder,mod,law,why,control,py,rs,log):
    prefix='cards/'+('B'+str(b) if b else 'interim')+'/CRAB-APPLES.'
    put(prefix+'json',json.dumps(data,indent=2,ensure_ascii=False)+'\n')
    page,n=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+small(data),template)
    need(n==1,'template')
    put(prefix+'html',page)
    proof='../../../'+folder+'/MAP.md' if b else '../../MAP.md'
    x=['# '+data['run'],'','[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs]('+proof+') · [Record](../../'+log+')',
       '','## '+data['question'],'',data['scope'],'','| Reader | Method |','|---|---|',
       '| [Python](../../'+py+') | '+data['python']+' |',
       '| [Rust](../../../'+rs+') | '+data['rust']+' |','','**Shared inputs** · '+data['shared'],'',
       '**Match** · '+data['finding']+'. '+data['breakdown']+'.','',why,'',control,'',
       '**Boundary** · '+data['limits'],'','Look for '+law+' in the '+mod+' study. From the quiet-line folder, use the command below.','',
       chr(96)+data['receipt']+chr(96),'',
       'SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.','',chr(96)+data['digest']+chr(96),'']
    if b:x.insert(3,'[Original executable check](../../../'+folder+('/compare.py)'if b==20 else '/check.py)')+' · [Original proof and program replay](../../results/original'+str(b)+'.txt)\n')
    put(prefix+'md','\n'.join(x))

def samples():
    cases=[('One promise',[[3,2]]),('Add a single receipt',[[3,2],[4,0]]),
           ('Add two singles',[[3,2],[4,0],[8,0]]),('Add the other group',[[3,2],[28,0]]),
           ('Final split only',[[31,2]]),('Nothing promised',[])]
    shown=[]
    saved=(here/'results/bench.txt').read_text()
    for name,rows in cases:
        tag=' '.join(str(a)+'='+str(b)for a,b in rows)or'blank'
        row=re.search(r'(?m)^FIVE '+re.escape(tag)+r' complete policies (\d+) worst (\d+)$',saved)
        sources=[]
        for s in range(32):
            obj=dict(format='PEACHES-rows-v1',scope='Offline service · edition 1',labels=['R'+str(i+1)for i in range(5)],rows=rows,view=s)
            ticket=make(obj);need(verify(ticket,obj)['status']=='same-interval','certificate')
            sources.append(ticket)
        need(max(t['range'][1]-t['range'][0]for t in sources)==int(row[2]),'worst bound')
        shown.append(dict(name=name,rows=rows,policies=int(row[1]),worst=int(row[2]),tickets=sources))
    return shown
def page():
    studies=cards()
    if '--cards-only'in sys.argv:return
    template=(here/'desk.html.in').read_text(encoding='utf8')
    skin=(desk/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(all(template.count(k)==1 for k in ('@@ROWS@@','@@STYLE@@','@@SEAL@@')),'missing field')
    text=template.replace('@@ROWS@@',small(dict(trail=studies,cases=samples()))).replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
    put('index.html',text)
    print('PASS ten study cards and one companion, 192 fully bound receipts, ten original reader records.')
if __name__=='__main__':page()
