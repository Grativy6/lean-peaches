"""Join the two readings and check both source extractors, plus the B01 inventory rule."""
from pathlib import Path
from collections import Counter
import hashlib,json,subprocess,sys,tempfile
from names import base,kit,need,get,crosswalk,graph,first
from register import bench,code
sys.path.insert(0,str(kit/'cold-reader'))
from handoff_check import compare

def encode(x):return json.dumps(x,separators=(',',':'),sort_keys=True,ensure_ascii=True).encode()
def digest(data):return hashlib.sha256(data).hexdigest()
def dictionary(names,plan):
    out={}
    for key,ids in names.items():
        for i in ids:
            tag=plan[i]
            need((key,tag) not in out,(key,tag,'multiple owners'))
            out[key,tag]=i
    return out

def evidence(names,data):
    for key,step in [('early',8),('later',34)]:
        for i in range(7,102):
            yield f"P {step} {i} {data['floors'][i-7]} {len(set(data[key][1:i+1]))}"
    for k,ids in names.items():
        for i in ids:yield f'H {k} {i}'
    for j,ids in enumerate(data['prior']):
        for i in ids:yield f'E {i} {j}'
    for name,ids in names.items():
        for stamp in sorted(set(data[p][i] for i in ids for p in ['early','later'])):
            both=[]
            for key in ('early','later'):
                hits=[i for i in ids if data[key][i]==stamp]
                need(len(hits)<=1,'ambiguous')
                both.append(hits[0] if hits else 0)
            yield f'X {name} {stamp} {both[0]} {both[1]}'

def collision_test(names,data):
    # Shared name, shared symbol, two possible marks dictionaries.
    books=[dictionary(names,data[p])for p in ['early','later']]
    overlap=set(books[0])&set(books[1])
    wrong=[(k,t,books[0][k,t],books[1][k,t])for k,t in overlap if books[0][k,t]!=books[1][k,t]]
    wrong.sort(key=lambda r:(max(r[2],r[3]),r))
    yes=len(overlap)-len(wrong)
    need(yes>=77 and len(wrong)>0,'expected controls')
    for book in books:
        need(len(book)==2251,'missing report')
        earlier={key:i for key,i in book.items() if i<=7}
        need(len(earlier)==77,'legacy size')
        for key,i in earlier.items():
            need(books[0][key]==books[1][key]==i,'unstable seven')
    for k,t,i,j in wrong:
        def inv(layer):
            return {'case':k,'scope':f'B101/{t}','evidence':{'rule':'exact name and mark',
                      'assignment':digest(encode(data[layer][1:]))}}
        a,b=map(inv,['early','later'])
        need(compare(a,b)['changed']==['assignment'],'missing different plan')
        need(compare(b,b)['status']=='equal','shared-error control')
        for x in [a,b]:del x['evidence']['assignment']
        need(compare(a,b)['status']=='equal','unobserved')
    print('BRIDGE key overlap',len(overlap),'same',yes,'conflicting',len(wrong),
          'one plan only',len(books[0])-len(overlap),'per direction')
    print('FIRST',*wrong[0])
    print('CLASHES',' '.join(f'{key}/{t}={i},{j}' for key,t,i,j in wrong))
    print('Control. All 77 legacy reports preserved. Recording only the stage and ruling leaves each conflict invisible.')
    return wrong

def check():
    data=bench(get())
    need(data==json.loads((base/'plan.json').read_bytes()),'wrong plan')
    names=get()
    for lang in ['lean','v']:
        f=base/('HeaderData.'+lang)
        need(code(data,lang=='lean')==f.read_text(),f.name)
    rows=list(evidence(names,data))
    source=('\n'.join(rows)+'\n').encode('ascii')
    paths=[str(kit/t['folder']/'common'/(t['module']+'.terms'))for t in crosswalk()]
    def request(obj):return ('\n'.join(paths+[' '.join(map(str,obj[key]))for key in ('early','later')])+'\n').encode()
    wrong=collision_test(names,data)
    counts=Counter(s[0]for s in rows)
    print('STREAM',len(rows),'rows',dict(counts),digest(source))
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'register'
        for level in ('0','3'):
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','opt-level='+level,str(base/'inspect.rs'),'-o',str(exe)],check=True,timeout=45)
            def run(t):
                return subprocess.run([exe],input=request(t),capture_output=True,timeout=30)
            got=run(data)
            need(got.returncode==0 and not got.stderr and got.stdout==source,('rust',got.stderr[:240]))
            altered={**data,'later':data['later'].copy()}
            altered['later'][8]=data['later'][3] # Same PriceLaw in B03 and B08.
            failure=run(altered)
            need(failure.returncode!=0 and b'table.insert' in failure.stderr,('bad plan not caught',failure.stderr[:600]))
            damaged={**data,'prior':[row[:]for row in data['prior']]}
            damaged['prior'][50].remove(6)
            variant=('\n'.join(evidence(names,damaged))+'\n').encode('ascii')
            need(got.stdout!=variant and b'E 6 50\n' not in variant and b'E 6 50\n' in got.stdout,'missing edge')
            print('MATCH Rust opt-level',level,'all rows. REJECT collided stamp and missing 6-50 edge.')
    return rows,wrong

if __name__=='__main__':check()
