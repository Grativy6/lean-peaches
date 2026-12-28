"""Compare every partition and witness. Use B13 separately on the reached clear groups."""
from pathlib import Path
from collections import defaultdict,Counter
from hashlib import sha256
from tempfile import TemporaryDirectory
from itertools import product
import json,subprocess,sys
from atlas import records,audit,serialize,old,here,need,play,check_tree
other=old.parent/'show-an-example'

def frozen(name,data):
    file=here/'results'/name
    if '--seed' in sys.argv and not file.exists():
        file.parent.mkdir(parents=True,exist_ok=True)
        with file.open('xb')as f:f.write(data)
    need(file.read_bytes()==data,name)

def encode(rows):
    return ''.join(json.dumps(x,separators=(',',':'))+'\n'for x in rows).encode('ascii')

def main():
    table=records();original=audit(table)
    deck=serialize(table)
    frozen('tiles.txt',deck)
    design=json.loads((old/'common/tree.json').read_bytes())
    # Keep the exact displayed tree and the shortest reconstruction distinct.
    doc={'original':original+1,'displayed':design,'partitions':table}
    frozen('plans.json',(json.dumps(doc,separators=(',',':'))+'\n').encode('ascii'))
    need([len({r['family']for r in table if r['depth']==k}) for k in (None,6,7)]==[4,2,1],'orbits')
    control=deck.splitlines()
    new=[list(line.split())for line in control]
    new[0][8],new[original][8]=new[original][8],new[0][8]
    need(Counter(x[8]for x in new)==Counter(x.split()[8] for x in control) and
         next(i for i,a in enumerate(new) if b' '.join(a)!=control[i])==0,'same totals')
    print('CONTROL swap depths 6 and 7. Totals unchanged, first different row 1.')
    sys.path.insert(0,str(other))
    import check
    need(check.ROOT==other,'wrong presenter')
    modes=['fixed','hidden','file']
    bad=['fixed 0 0 0','hidden 1 0 0','file 4 4 1','fixed 3 0 2','hidden 3 0 -1',
         'offer 3 0 1','hidden 5 1','fixed 1025 2 1','file 3 2 1 extra','']
    req=[];want=[]
    for n,x,b in check.grid(2,128)+check.grid(1024,1024):
        req.extend(f'{mode} {n} {x} {b}' for mode in modes)
        want.extend(check.predictions(n,x,b))
    req.extend(bad);want.extend('invalid'for _ in bad)
    need(len(req)==55684 and len(set(req))==len(req),'presenter grid')
    trace=encode(zip(req,want,strict=True))
    print('PRESENTER',len(req),sha256(trace).hexdigest())
    # Map the sender, actual pair and branch through the real formatter, one tree at a time.
    index={q:i for i,q in enumerate(req)}
    def join(outputs):
        observations=[]
        for number,tree in [(0,design)]+[(i,t['tree']) for i,t in enumerate(table,1) if t['tree']is not None]:
            groups=defaultdict(list)
            for x,y in product(range(8),repeat=2):
                bits,clear=play(tree,x,y)
                if clear:groups[bits].append((x,y))
            need(len(groups)==8,'wrong groups')
            floor={mode:64 for mode in modes}
            for bits,cases in sorted(groups.items()):
                n=len(cases)
                grouped=defaultdict(set)
                for x,b in product(range(n),range(2)):
                    for mode in modes:
                        line=outputs[index[f'{mode} {n} {x} {b}']]
                        shown=int(line.split()[0])
                        need(0<=shown<n and shown!=x,'actual shown')
                        grouped[mode,line].add(cases[x])
                for (mode,line),origins in sorted(grouped.items()):
                    floor[mode]=min(floor[mode],len(origins))
                    observations.append([number,bits,mode,line,sorted(origins)])
                if number==0 and bits=='10001':
                    need(cases==[(0,1),(2,1),(6,1)],cases)
                    need(grouped['hidden','1 example.txt']=={(0,1),(6,1)},'hidden example')
                    need(grouped['file','1 method-A.txt']=={(0,1)},'file example')
            need([floor[k]for k in modes]==[1,2,1],(number,floor))
        return encode(observations)
    result=join(want)
    print('BRIDGE',len(result.splitlines()),sha256(result).hexdigest())
    frozen('releases.jsonl',result)
    with TemporaryDirectory()as tmp:
        exe=Path(tmp)/'read'
        for level in [0,3]:
            def build(file):
                subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={level}',file,'-o',exe],
                               check=True,timeout=100)
            def send(data=b''):
                run=subprocess.run([exe],input=data,capture_output=True,check=True,timeout=65)
                need(not run.stderr,'unexpected stderr');return run.stdout
            build(here/'partition.rs')
            actual=send()
            need(actual==deck,'different partition or price')
            build(old/'rust/tree.rs')
            displayed=send().decode().splitlines()
            need(displayed[:4]==['floor 1 4','floor 2 4','floor 3 6','floor 4 99'],'old floor')
            need(displayed[4:]==[f'{x} {y} {play(design,x,y)[0]} {int(play(design,x,y)[1])}'
                 for x,y in product(range(8),repeat=2)],'tree path changed')
            build(other/'rust/presenter.rs')
            for rev in (False,True):
                given=req[::-1]if rev else req
                got=send(('\n'.join(given)+'\n').encode()).decode('ascii').splitlines()
                if rev:got.reverse()
                need(got==want and join(got)==result,'Rust reports')
                pos=index['file 3 0 0']
                need(got[pos]=='1 method-A.txt','control fixture')
                got[pos]='1 method-B.txt'
                need(next(i for i,row in enumerate(got)if row!=want[i])==pos,'masked branch')
            print('PASS Rust',level,'all partitions, original tree paths, presenter in both orders, 31 trees, wrong filename caught')
if __name__=='__main__':main()
