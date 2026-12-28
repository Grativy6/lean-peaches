"""Check the local reading desk and edition inputs. --seed creates missing files only."""
import re,json,sys,hashlib
from construct import bind,path,desk,crosswalk,get,need
import guard
def put(f,text):
    if '--seed' in sys.argv:f.parent.mkdir(parents=True,exist_ok=True)
    bind(f,text,'--seed' in sys.argv)
def compact(obj):return json.dumps(obj,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
def meta():return json.loads((path/'cards.json').read_text())
def short(n):return 'B%02d'%n
def link(t):return '../'+t['folder']+'/common/'+t['module']+'.terms'
def gen():
    rows=crosswalk()
    stubs=[]
    template=(desk/'crab-apples/Crab-Apples.html').read_text()
    for card in meta():
        b=card['b'];row=rows[b-1];id=short(b);root=path/'cards'/id;log=card['log']
        output=(path/'results'/(log+'.txt')).read_text()
        prefix={8:'STREAM 33520',9:'BOTH 298615',10:'STREAM 10 167481 167481',11:'STREAM 11 218463 218463'}[b]
        digest=re.search(r'(?m)^'+prefix+r' ([a-f0-9]{64})$',output)[1]
        need(sum(line.startswith('PASS Rust')for line in output.splitlines())==(2 if b==8 else 4),id)
        data={k:card[k]for k in ('question','scope','python','rust','shared','finding','breakdown','limits')}
        data.update(run=id+(' companion' if b==8 else '')+' · '+card['run'],date='27 Dec 2026',status='Match',
                    receipt=card['receipt']+' · results/'+log+'.txt',digest=digest)
        put(root/'CRAB-APPLES.json',json.dumps(data,ensure_ascii=False,indent=2)+'\n')
        out,n=re.subn('(<script id="saved" type="application/json">)[^<]*',lambda m:m[1]+compact(data),template)
        need(n==1,id);put(root/'CRAB-APPLES.html',out)
        proof=('../../MAP.md' if b==8 else '../../../'+row['folder']+'/MAP.md')
        md=['# '+data['run'],'','[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map]('+proof+')',
            '','## '+card['question'],'',card['scope'],'',card['method'],'','| Reader | What it did |','|---|---|',
            '| [Python](../../'+card['source']+') | '+card['python']+' |',
            '| [Rust](../../../'+card['rustfile']+') | '+card['rust']+' |','',
            '**Shared inputs** · '+card['shared'],'','**Match** · '+card['finding']+'. '+card['breakdown']+'.','',
            card['evidence'],'','**Boundary** · '+card['limits'],'',
            'Run from the two-books directory with `'+card['receipt']+'`. [Original comparison output](../../results/'+log+'.txt).',
            '','SHA-256 `'+digest+'`','']
        put(root/'CRAB-APPLES.md','\n'.join(md))
        stubs.append([b,card['question'],card['finding'],card['limits'],row['folder']])
    return stubs
def export():
    rows=crosswalk()
    stubs=gen()
    titles=[(t['module'],t['title'],t['public_id'],link(t)) for t in rows]
    ids=[8,24,26,28,33,34,45]
    def bits(book,word):
        return {name:slot for (name,slot),t in book.items() if int(t[1:])==word}
    early,late=[guard.parse((path/'examples'/(f+'.tsv')).read_text()) for f in ('early','late')]
    pairs=[]
    for (name,mark),state in guard.scan(early,late):
        key=name,mark
        a,b=[int(t.get(key,'B0')[1:])for t in (early,late)]
        pairs.append([name,int(mark),a,b,state])
    need(len(pairs)==2269 and [u for u in pairs if u[-1]=='conflict']==[['PriceLaw',2,34,8,'conflict']],'issued cases')
    need([j for j in range(1,102)if bits(early,j)!=bits(late,j)]==[8,34],'changed modules')
    d=json.loads((path/'books.json').read_bytes())
    official=get()
    options=[]
    for k in ids:
        row=rows[k-1]
        mat=(desk/row['folder']/'MAP.md').read_text(encoding='utf8')
        r=next(x for x in mat.splitlines()if x.startswith('| PriceLaw |')).split('|')
        need([i for i in official['PriceLaw']if d['byOwner'][str(k)][i]==2]==[k],k)
        options.append([k,r[4].strip(),r[2].strip(),r[3].strip(),'../'+row['folder']+'/MAP.md'])
    data=compact(dict(rows=titles,owners=options,messages=pairs,cards=stubs))
    page=(path/'desk.html.in').read_text(encoding='utf8')
    style=(desk/'comparisons/desk.html.in').read_text(encoding='utf8')
    need(page.count('@@ROWS@@')==page.count('@@STYLE@@')==page.count('@@SEAL@@')==1,'template fields')
    html=page.replace('@@ROWS@@',data).replace('@@STYLE@@',style.split('<style>')[1].split('</style>')[0]).replace('@@SEAL@@',style.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>')
    put(path/'index.html',html)
    print('PASS 2269 possible requests, 7 owner links, 101 module links, 4 reader cards.')
if __name__=='__main__':
    if '--cards-only'in sys.argv:gen()
    else:export()
