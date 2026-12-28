"""Build only missing files with --seed. Always compare against the fixed run data."""
from pathlib import Path
import hashlib,sys,re,json
here=Path(__file__).resolve().parent
kit=here.parent
sys.path.insert(0,str(kit/'gather'))
from render import template,compact,data,need,sha,put
def card(spec):
    entry=dict(spec);name=entry.pop('name');py=entry.pop('py');rs=entry.pop('rs');a=entry.pop('anchor')
    R=data(here/'results'/(name+'.json'))
    need(R['study']==name and R['levels']==[0,3]and R['orders']==['forward','reverse'],'identity')
    for f,d in R['source'].items():need(sha(kit/f)==d,f)
    need(hashlib.sha256(json.dumps(R['replies'],sort_keys=True,separators=(',',':')).encode()).hexdigest()==R['digest'],'record')
    need(R['requests']==len(R['replies'])and R['rejected']==12,'coverage')
    c=R['control'];i,j=c['positions']
    need(len(set(c['before']))==2 and i<j<R['replies'][c['request']][2],'control')
    folder=here/'cards'/name
    entry.update(date='28 Dec 2026',digest=R['digest'],status='Match',receipt='python3 -B '+py+' --check · results/'+name+'.json',
        breakdown=f"{R['requests']} requests · 12 rejections · two orders at two compiler settings")
    put(folder/'CRAB-APPLES.json',json.dumps(entry,ensure_ascii=False,indent=2)+'\n')
    skin=(here.parent/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    body,hits=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+compact(entry),skin)
    need(hits==1,'saved tag')
    put(folder/'CRAB-APPLES.html',body)
    put(folder/'CRAB-APPLES.md','\n'.join(['# '+entry['run'],'','[Try the desk](../../index.html#'+a+') · [Argument](../../ARGUMENT.md) · [Map](../../MAP.md) · [Print](CRAB-APPLES.pdf) · [Editable](CRAB-APPLES.html)','',
        '## '+entry['question'],'',entry['scope'],'','[Python](../../'+py.split()[0]+') · '+entry['python'],'','[Rust](../../'+rs+') · '+entry['rust'],'',
        'Shared inputs · '+entry['shared'],'','Match · '+entry['finding'],'',entry['breakdown']+'.','',entry['limits'],'',
        f"The control trades bytes {i} and {j} in reply {c['request']}, counting from zero. Both locations must be caught.",'',
        'Run `python3 -B '+py+' --check` to compare the [ordered record](../../results/'+name+'.json).','',R['digest'],'']))

    return R

def paired():
    links={}
    for prefix,l,r,bad in [('',72,69,15),('grove-',64,64,15),('lens-',61,61,9)]:
        f=prefix.strip('-');ledger=data(here/f/'claims.json')
        for name in ledger['names']:
            need(name not in links,'duplicate claim')
            item=name.split('.')[0]
            links[name]=dict(folder=f,proof=prefix,lean=(here/f/'lean'/(item+'.lean')).relative_to(here).as_posix(),
                            rocq=(here/f/'rocq'/(item+'.v')).relative_to(here).as_posix())
        for lang,count,ext in [('lean',l,'.lean'),('rocq',r,'.v')]:
            log=(here/'results'/(prefix+lang+'.txt')).read_text(encoding='utf8')
            need(f'PASS {lang} {count} named results'in log and log.count('REJECT ')==bad,prefix+lang)
            names=ledger['names']+ledger['helpers'+lang.capitalize()]
            need(len(set(names))==count and all((("'"+a+"'") if lang=='lean'else (a+' Closed under the global context'))in log for a in names),prefix+lang)
            for name in ledger['prior']+ledger['modules']:
                folder=f if name in ledger['modules']else 'grove' if name in ('Horizon','Shift','Weave','Echo','Double','Plate')else ''
                path=here/folder/lang/(name+ext)
                need('Source '+path.name+' '+sha(path)in log,name)
            need('PASS rocqchk'in log if lang=='rocq'else 'PASS lean4lean on same export'in log and 'PASS leanchecker'in log,lang)
    need(len(links)==194,'name count')
    src=(here/'Link.lean').read_text(encoding='utf8')
    names=re.findall('^theorem (\\w+)',src,re.M)
    b=(src+''.join('#print axioms GoldLink.'+n+'\n'for n in names)).encode()
    log=(here/'results/real.txt').read_text(encoding='utf8');pins=data(here/'sources.json')
    need('PASS Link '+hashlib.sha256(b).hexdigest()in log and 'PASS Dial '+sha(here/'lean/Dial.lean')in log,'bridge')
    need(pins['inputs']['proofs/GoldenResidual.lean'] in log and 'PASS leanchecker Link'in log and 'REJECT scale edit'in log,'parent')
    return links

def entry(item,links):
    name=item['name'];folder=here/'cards'/name;driver=item['driver'];red=name+'.json'
    key={k:item[k]for k in ['name','question','scope','python','rust','shared','limits','finding']}
    key.update(run=name+' · '+item['title'],py=driver+'.py '+name,rs=driver+'.rs',anchor=name)
    raw=card(key)
    termRows=[];chan=[]
    for t in item['terms']:
        reference=links[t];prefix=reference['proof']
        row=f"| {t} | [Lean](../../{reference['lean']}) | [Rocq](../../{reference['rocq']}) | [Lean](../../results/{prefix}lean.txt) · [Rocq](../../results/{prefix}rocq.txt) |"
        termRows.append(row);chan.append('@@ '+name+'_'+t.replace('.','_')+'\n'+t+'\n')
    put(folder/'selection.terms',''.join(chan))
    read=['# '+name+' · '+item['title'],'','[Try this basket](../../index.html#'+name+') · [Comparison](CRAB-APPLES.md) · [Print](CRAB-APPLES.pdf) · [All eight](../../README.md)','',
        '## '+item['question'],'',item['control'],'','## What survived','',item['finding'],'',item['limits'],'',
        '[Read the argument](../../ARGUMENT.md) · [Source and scope](../../MAP.md) · [Named selection](selection.terms) · [Reopen the record](../../results/'+red+')','',
        '| Claim | Peach | Pear | Source checks |','|---|---|---|',*termRows,'',
        'From the study root run '+chr(96)+'python3 -B '+driver+'.py '+name+' --check'+chr(96)+' for the finite comparison. The [proof map](../../MAP.md) gives the kernel commands and each conjecture’s limits.','',
        '## Unresolved','',item['next'],'']
    put(folder/'README.md','\n'.join(read))
    return raw
def review():
    entries=data(here/'baskets.json')
    need([r['name']for r in entries]==[f'B{n}'for n in range(102,110)],'numbering')
    links=paired();selection={}
    series={}
    for t in entries:
        k=t['name'];r=entry(t,links)
        selection[k]=dict(at=t['terms'][0],links=links[t['terms'][0]],card=sha(here/'cards'/k/'CRAB-APPLES.json'),source=sha(here/'results'/(k+'.json')),terms=sha(here/'cards'/k/'selection.terms'))
        series[k]=r['details']
    need(len(set(r['at']for r in selection.values()))==8,'separate core claims')
    put(here/'index.json',json.dumps(selection,indent=2)+'\n')
    need(series['B104']['through'][2]==[10000,2299,36294],'shell')
    need(sum(len(t['routes'])for t in series['B105']['cases'])==252,'packet count')
    need(series['B103']['limits'][-2]==[4184,963,1538],'scale table')
    # The 962 rejects in the proof are exactly the separately supplied finite witnesses.
    s=(here/'lens/lean/Lower.lean').read_text(encoding='utf8')
    v=(here/'lens/rocq/Lower.v').read_text(encoding='utf8')
    def words(x,sep):
        return [divmod(int(n),8192)for values in re.findall(r'(?m)^(?:def|Definition) slip\d+.*\[(\d[0-9,;]*)\]',x)for n in values.split(sep)]
    codes=words(s,',')
    need(codes==words(v,';')==[tuple(p)for p in series['B103']['first'][:962]],'lower controls')
    groups=[series['B'+str(k)]['rows'][-2]['first']for k in (106,107,108)]
    need([(f['left'],f['right'])for f in groups]==[(151,4332),(268,4449),(3025,20736)],'champions')
    if '--cards-only'not in sys.argv:
        raw=(here/'desk.html.in').read_text(encoding='utf8')
        put(here/'index.html',template(kit,raw,dict(cards=entries,series=series,proof=selection)))
    print('PASS B102–B109. Eight cards and primary claims, 194 shared names, three helpers, six proof logs, one real client and 962 explicit counterexamples.')
if __name__=='__main__':review()
