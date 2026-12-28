"""The proposed chain replacements are checked against the Rust distance graph."""
from post import here,slips,need,DOOR,parse,encode,inventory,alphabet,canonical,length,examine,compact
from compare import sha,visit,pack,TemporaryDirectory,hashlib,subprocess,os,sys
from collections import Counter,defaultdict
from lostmail import show
from itertools import combinations_with_replacement
files=[here/p for p in ['post.py','routes.py','mail.rs','orders.py','compare.py']]+[here.parent/'the-lost-slip/lostmail.py']

def families(rows):
    index={t:i for i,t in enumerate(rows)}
    need(len(index)==5074,'shape inventory')
    groups=defaultdict(list)
    edges=[set()for _ in rows]
    costs=Counter()
    for i,row in enumerate(rows):
        groups[index[canonical(row)]].append(i)
        for old in (3,5):
            if old not in row:continue
            a=list(row);a.remove(old);a.append(old+2)
            dst=tuple(sorted(a))
            if dst not in index:continue
            j=index[dst]
            edges[i].add(j);edges[j].add(i)
            costs[old]+=1
    isolated=agree=0
    for rep,part in groups.items():
        need(rep==min(part),'not the first index')
        desk=[rep];found={rep}
        for i in desk:
            for j in edges[i]-found:found.add(j);desk.append(j)
        need(found==set(part),'component mismatch')
        if len(part)==1:isolated+=1
        elif length(rows[rep])%2==0:agree+=1
        for i in part:
            need((length(rows[i])-rows[i].count(5))%2==length(rows[rep])%2,'chart inconsistency')
    wrong=[(i,j)for i,ns in enumerate(edges)for j in ns if i<j and length(canonical(rows[i]))%2==1]
    records=[]
    for i,row in enumerate(rows):
        answers=[str(index[canonical(row)]),str(length(row)),''.join(str(v%2)for v in (length(row),row.count(5),len(row))),
            show(sorted(edges[i]))]
        records.append((f'node {i}',' '.join(answers)))
    return records,dict(components=len(groups),isolated=isolated,largest=max(map(len,groups.values())),
          exchanges=[costs[3],costs[5]],agreeActive=agree,disagreeActive=len(groups)-isolated-agree,
          unsafeLinks=len(wrong),firstMismatch=[rows[i]for i in wrong[0]])

def letters(rows):
    work={parse(DOOR),parse('- 2,2,2,2,2,3'),parse('- 2,2,2,2,3,3'),parse('- -')}
    for ns in rows[::43]:
        a,b=slips(ns)
        if len(a)+len(b)<=23:work.add((a,b))
        if len(a)+len(b)<=24:work.add((a,b[:-1]))
        work.add((a,b[:-2]))
        if len(a)+len(b)<=23:work.add((a,tuple(sorted(b[:-1]+(1000000,)))))
    for i in range(6,9):
        for b in combinations_with_replacement((2,3,4),i):work.add(((),b))
    outcomes=defaultdict(Counter);ex=[];out=[]
    for p in sorted(work):
        for mode,word in alphabet():
            reply=examine(p,mode,word)
            out.append((mode+' '+word+' '+encode(p),compact(reply)))
            outcomes[mode][reply['verdict']]+=1
            if p==parse(DOOR):ex.append(reply)
            if mode in ('slips','fives','named'):need(reply['verdict']!='conflict','unprotected case')
    return out,dict(deliveries=len(work),summary=outcomes,door=ex)

def run():
    rows=inventory()
    first,info=families(rows)
    second,details=letters(rows)
    bad=['','node 5074','slips - 1 1','named 1 2 3','fives 2 1 3','pooled 1 0 -','plain - 00 2',
        'plain - - '+show([2]*24)]
    table=first+second+[(q,'invalid')for q in bad]
    req,exp=zip(*table,strict=True)
    probe=req.index('slips 1 '+DOOR)
    data='\n'.join([str(len(rows)),*map(show,rows)])+'\n'
    with TemporaryDirectory()as td:
        for k in [0,3]:
            exe=type(here)(td)/('mail'+str(k)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-C','overflow-checks=yes','-C',f'opt-level={k}','-Dwarnings',here/'mail.rs','-o',exe],check=True,timeout=160)
            for reverse in (False,True):
                wire=data+'\n'.join(req[::-1]if reverse else req)+'\n'
                p=subprocess.run([exe],input=wire.encode(),capture_output=True,check=True,timeout=210)
                a=p.stdout.decode('ascii').splitlines()
                need(not p.stderr and len(a)==len(req),'transport')
                if reverse:a.reverse()
                def mismatch():
                    return next((j for j,(x,y)in enumerate(zip(exp,a,strict=True))if x!=y),None)
                at=mismatch()
                if at is not None:raise ValueError((at,req[at],a[at],exp[at]))
                a[probe]='hold'
                need(mismatch()==probe,'missed the changed rule')
    return dict(b=57,folder='without-drawers',requests=len(table),invalid=len(bad),levels=[0,3],orders=['forward','reverse'],
        digest=visit(table),inventory=hashlib.sha256(data.encode('ascii')).hexdigest(),
        source={p.name:sha(p)for p in files},control=dict(index=probe+1,request=req[probe],answer=exp[probe]),
        details=dict(graph=info,**details))
if __name__=='__main__':
    data=(pack(run())+'\n').encode()
    if '--check'in sys.argv:need(data==(here/'results/routes.json').read_bytes(),'saved answer changed')
    sys.stdout.buffer.write(data)
