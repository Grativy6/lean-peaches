"""A second reading of B09. Seven candidate owners and 17-item controls are different experiments."""
from pathlib import Path
import sys,tempfile,subprocess,json
from collections import Counter
from hashlib import sha256
from itertools import product
import guard
here=Path(__file__).resolve().parent
source=here.parent/'private-lists'
sys.path.insert(0,str(source))
from check import grid,oracle,require

def rows():
    seven=[(7,a,b,k)for a,b,k in product(range(128),range(128),range(8))]
    seventeen=[(17,i,131071-i,8) for i in range(131072)]
    extra=[(17,a,b,k) for a,b in [(0,0),(1,1),(131071,131071)]for k in range(18)]
    bad=['1 1 1','1 0 0 2','18 0 0 5','0 1 0 0','1 1 2 1','3 1 0 -1','0 0 0 0 extra','']
    tests=grid(6)
    require(len(tests)==sum(4**i*(i+1)for i in range(7))==36409,'small grid')
    require(len(seven)==len(seventeen)==131072 and set(seven).isdisjoint(seventeen),'different grids')
    requests=tests+seventeen+extra
    def answer(test):
        return (' '.join(map(str,test)),' '.join(oracle(*test)))
    return [answer(q)for q in requests]+[(s,'invalid')for s in bad], [answer(q)for q in seven]

def coverage(rows):
    records=Counter()
    for request,result in rows:
        n,x,y,k=map(int,request.split())
        direct,switched,summary=result.split()
        require(direct[-1]==switched[-1]==summary==str(int(not (x&y))),'verdict')
        for t,obs in enumerate([direct,switched,summary]):records[k,t,obs]+=1
    for k in range(8):
        for t in [0,1]:
            require(sum(1 for a,b,c in records if a==k and b==t)==255,'public support')
            require(records[k,t,'00000001']==128,'empty observation')
        require(records[k,2,'1']==3**7,'joint support')
    print('PASS every opening length has 255 direct and 255 switched paths separately. Empty clear path 128 pairs, verdict alone 2187.')

def inbound():
    a,b=[guard.parse((here/'examples'/f).read_text())for f in ['early.tsv','late.tsv']]
    codes=[8,24,26,28,33,34,45]
    differences=sorted(set(a.items())^set(b.items()))
    changed={int(id[1:])for tag,id in differences}
    require(changed=={8,34} and len(differences)==38,'two changed owners')
    mask=sum(1<<i for i,v in enumerate(codes)if v in changed)
    require(mask==33,'bit order')
    # An outside observer that knows the policy but sees only a request pulse.
    seen=Counter(st for key,st in guard.scan(a,b))
    require(seen=={'shared':2232,'conflict':1,'only-a':18,'only-b':18},'guard')
    print('Seven-bit change mask',mask,'order',codes)
    for trusted in (False,True):
        watch=[key for key,st in guard.scan(a,b)if guard.decision(a,b,key,trusted)['subject'] is None]
        print('REQUEST',('valid either' if trusted else 'strict'),'possible slips',len(watch),
              'known sender A',sum(x in a for x in watch),'known sender B',sum(x in b for x in watch))
        require(len(watch)==(1 if trusted else 37),'pulse')
        if trusted:require(watch==[('PriceLaw','2')],'exact name')
    # Three possible observations of the same pair. A hypothetical observer knows
    # the order, opening length and algorithm, but does not know either input list.
    target=oracle(7,mask,6,1)
    require(target==('01000011','00001101','1'),target)
    patterns=[]
    for m,result in enumerate(target):
        pairs=[(x,y) for x,y in product(range(128),repeat=2)if oracle(7,x,y,1)[m]==result]
        label=(len({x for x,_ in pairs}),len({y for _,y in pairs}),len(pairs))
        patterns.append(label)
        print('LISTS',m,'trace',result,'candidate A, B, pairs',*label)
    # One zero at the front and two other zeroes required by buyer bits leave four free.
    require(patterns==[(1,32,32),(16,2,32),(128,128,2187)],'side information')
    return target
def serialize(data):
    return ''.join(json.dumps(row,separators=(',',':'))+'\n' for row in data).encode('ascii')
def digest(data):return sha256(serialize(data)).hexdigest()
def main():
    inbound()
    base,more=rows()
    require(len(base)==167543 and len(more)==131072,'counts')
    coverage(more)
    data=base+more
    print('ORIGINAL',len(base),digest(base))
    print('SEVEN',len(more),digest(more))
    print('BOTH',len(data),digest(data))
    start=36409
    changed=base[:start]+more+base[start+len(more):]
    require(len(base)==len(changed) and digest(changed)!=digest(base),'same size')
    print('CONTROL replacing complementary queries with the full seven-row grid preserves the count but changes the digest.')
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'checks'
        for opt in (0,3):
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',source/'rust/checklists.rs','-o',exe],
                    check=True,timeout=60)
            for reverse in (False,True):
                req=[s for s,_ in data]
                order=req[::-1]if reverse else req
                trial=subprocess.run([exe],input=('\n'.join(order)+'\n').encode(),capture_output=True,check=True,timeout=100)
                out=trial.stdout.decode().split('\n')
                require(out.pop()=='' and not trial.stderr and len(out)==len(data),'framing')
                if reverse:out.reverse()
                returned=list(zip(req,out,strict=True))
                require(returned==data and digest(returned)==digest(data),'Rust result')
                pos=len(base)+8*(33*128+6)+1
                require(req[pos]=='7 33 6 1','test coordinate')
                # Replace the switched path with the direct path, leaving the verdict untouched.
                l,r,j=out[pos].split()
                require(l!=r and l[-1]==r[-1]==j,'control case')
                out[pos]=' '.join([l,l,j])
                require(next(i for i,x in enumerate(out)if x!=data[i][1])==pos,'false explanation')
                print('PASS Rust',opt,'reverse',reverse,'reject same verdict wrong path at',pos+1)
if __name__=='__main__':main()
