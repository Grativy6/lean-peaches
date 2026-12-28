"""Check the exact input to both kernels and compare two readers on all seven plans."""
import sys,subprocess,tempfile,json,re
from pathlib import Path
from collections import Counter
from hashlib import sha256
from construct import need,path,crosswalk,get,bind,desk,main as verify_witness
import directory
import guard
from register import code
ROOTS=[8,24,26,28,33,34,45]
def read(name):return json.loads((path/name).read_text())
def sha(x):return sha256(x).hexdigest()
def token(i):return f'B{i:02}'
def report(desc,items):
    target=path/'examples'/(desc+'.tsv')
    data=''.join(f'{k}\t{q}\t{token(i)}\n' for (k,q),i in sorted(items.items()))
    if '--seed'in sys.argv:target.parent.mkdir(exist_ok=True)
    bind(target,data,'--seed' in sys.argv)
    return guard.parse(data)
def raw(terms,plan):
    return {(s,plan[i]):i for s,r in terms.items() for i in r}
def check_pins(terms):
    # Pin both earlier proof tables to this source graph. Those proofs use one-based IDs.
    old=json.loads((desk/'comparisons/plan.json').read_bytes())
    for lang in ('lean','v'):
        need(code(old,lang=='lean')==(desk/'comparisons'/('HeaderData.'+lang)).read_text(),'table drift')
    edges={(i,j)for r in terms.values()for i in r for j in r if i<j}
    hits=[(i,j)for j,l in enumerate(old['prior']) for i in l]
    need(len(hits)==len(set(hits))==968 and set(hits)==edges,'mismatched graph')
    return hits
def stream():
    terms=get()
    need([k for k,row in terms.items() if 8 in row and 34 in row]==['PriceLaw'],'extra common names')
    data=read('books.json')
    need(data['holders']==terms['PriceLaw'],'owners')
    shared=directory.census()[0]
    lines=[]
    for idx,k in enumerate(shared):lines.append(f"H {idx} {k} "+','.join(map(str,terms[k])))
    for i,j in check_pins(terms):lines.append(f'E {i} {j}')
    books={};summary={}
    for owner in ROOTS:
        plan=data['byOwner'][str(owner)]
        need(plan[:8]==[0,1,1,1,0,0,2,0] and len(plan)==102,'pinned prefix')
        for p in range(7,102):
            key='DeskLaw'if p<=34 else'ExactLaw'
            cap=sum(j<=p for j in terms[key])+int(p==(34 if owner==8 else 8))
            need(set(plan[1:p+1])==set(range(cap)),(p,owner))
            lines.append(f'P {owner} {p} {cap}')
        entries=raw(terms,plan)
        need(len(entries)==2251 and entries['PriceLaw',2]==owner,owner)
        for (k,q),i in sorted(entries.items()):lines.append(f'D {owner} {k} {q} {i}')
        books[owner]=entries
    need(set(books)==set(ROOTS),'coverage')
    for w in ROOTS[1:]:
        a,b=books[w],books[8]
        states=Counter()
        left={(s,str(m)):token(i)for (s,m),i in a.items()}
        right={(s,str(m)):token(i)for (s,m),i in b.items()}
        if w==34:
            need(left==report('early',a) and right==report('late',b),'TSV copy')
        for key in sorted(a.keys()|b.keys()):
            x,y=a.get(key,0),b.get(key,0)
            t=(key[0],str(key[1]))
            strict,loose=[guard.decision(left,right,t,flag)for flag in (False,True)]
            states[strict['result']]+=1
            val=lambda result:int(result['subject'][1:])if result['subject']else 0
            lines.append(f'G {w} {key[0]} {key[1]} {x} {y} {val(strict)} {val(loose)}')
        need(guard.check(left,right,('PriceLaw','2'))=='conflict','must disagree')
        if w==34:need(states=={'shared':2232,'only-a':18,'only-b':18,'conflict':1},states)
        summary[w]=dict(states)
    return ('\n'.join(lines)+'\n').encode('ascii'),summary

def control():
    for bad in ('','A\t1\tB3\nA\t1\tB3\n','A\t1\tB3\nA\t1\tB4','A\t\t1','A\t1','bad\t0\tT\t1',' A\t1\tX'):
        try:guard.parse(bad)
        except ValueError:pass
        else:raise ValueError('accepted malformed dictionary')
    # A third-party user may supply these files without the rest of the kit.
    def cli(a,b,extra,status):
        p=subprocess.run([sys.executable,'-B',path/'guard.py',path/'examples'/(a+'.tsv'),path/'examples'/(b+'.tsv'),*extra],
          capture_output=True,check=False,timeout=10)
        need(p.returncode==status and not p.stderr,(extra,p.stderr))
        return json.loads(p.stdout)
    cases=[('PriceLaw','2','conflict',None),('BitsLaw','1','shared','B01'),
           ('ColorLaw','3','only-a','B08'),('ColorLaw','2','only-b','B08'),('X','0','unknown',None)]
    for s,m,state,output in cases:
        for trusted in (False,True):
            res=cli('early','late',['--slip',s,m]+['--valid-either']*trusted,int(not (output and (trusted or state=='shared'))))
            need(res==dict(result=state,subject=output if trusted or state=='shared' else None),res)
    need(cli('early','late',[],1)['unresolved']==37,'strict')
    need(cli('early','late',['--valid-either'],1)['unresolved']==1,'valid')
    need(cli('early','early',['--slip','PriceLaw','2'],0)['subject']=='B34','copied early')
    need(cli('late','late',['--slip','PriceLaw','2'],0)['subject']=='B08','copied late')
    print('PASS 14 CLI controls and 7 malformed dictionaries. Two copies of the same book can hide a real disagreement.')

def main():
    verify_witness();directory.main()
    expected,rows=stream()
    control()
    for n,counts in rows.items():print('EARLY',n,counts)
    data=read('books.json')['byOwner']
    paths=[str(desk/t['folder']/'common'/(t['module']+'.terms'))for t in crosswalk()]
    def packet(plans):return ('\n'.join(paths+[' '.join(map(str,plans[str(i)]))for i in ROOTS])+'\n').encode()
    print('STREAM',expected.count(b'\n'),sha(expected))
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'book'
        for level in ['0','3']:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','opt-level='+level,path/'read.rs','-o',exe],check=True,timeout=80)
            def go(x):return subprocess.run([exe],input=packet(x),capture_output=True,timeout=40)
            p=go(data)
            need(p.returncode==0 and p.stdout==expected and not p.stderr,('reader mismatch',p.stderr[:220]))
            bad={**data,'34':data['34'].copy()};bad['34'][34]=bad['34'][8]
            q=go(bad);need(q.returncode!=0 and b'duplicate mark' in q.stderr,'duplicate not detected')
            before=b'G 34 PriceLaw 2 34 8 0 0\n'
            need(expected.count(before)==1,'probe')
            mutated=p.stdout.replace(before,b'G 34 PriceLaw 2 34 8 34 34\n')
            need(mutated!=expected and mutated.count(b'\n')==expected.count(b'\n'),'count control')
            print('PASS Rust',level,'all rows. Reject a duplicated mark and a wrong answer at unchanged row count.')
if __name__=='__main__': main()
