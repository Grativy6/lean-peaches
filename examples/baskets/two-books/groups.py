"""Snapshot B10 or B11 with a stream digest and a changed-output control. One interpreter per kit."""
from pathlib import Path
import hashlib,itertools,json,subprocess,tempfile,sys
here=Path(__file__).resolve().parent
family={10:'room-for-both',11:'one-more-pair'}
def require(ok,x):
    if not ok:raise ValueError(x)
def digest(data):return hashlib.sha256(data).hexdigest()
def sequence(rows):
    stream=hashlib.sha256()
    for v in rows:stream.update((json.dumps(v,separators=(',',':'))+'\n').encode())
    return stream.hexdigest()
def words(xs):return ' '.join(map(str,xs))
def complements():return [(17,i,131071-i)for i in range(131072)]
def block10():
    return [(17,i,j<<9)for i,j in itertools.product(range(512),range(256))]
def shared():
    c=complements()
    d=block10()
    require(len(set(c))==len(set(d))==131072 and set(c)&set(d)=={(17,511,130560)},'intersection')
    print('TRIPLES COMP',sequence(c),'RECT',sequence(d))
    print('ONE shared input after retaining n and both masks and fixing B09 and B10 opening length 8.')
def inputs10(c):
    require(c.digest(c.SOURCE)==c.EXPECTED==digest((here.parent/'private-lists/rust/checklists.rs').read_bytes()),'borrowed reader')
    rows=[q for n in range(7) for k in range(n+1) for q in c.batch(n,k)]
    lim=len(rows)
    rows.extend((n,a,b,8)for n,a,b in block10())
    require(lim==36409 and len(rows)==167481,'B10 coverage')
    reference=[c.oracle(*q)for q in rows]
    require(set(reference[lim:])=={'0'*17+'1'},'B10 rectangle')
    print('CONTROL empty-class receipt would be identical on 131072 copies of the first row.')
    blank=['0'*17+'1']*131072
    require(sequence(zip(rows[lim:],blank))!=sequence(zip([rows[lim]]*len(blank),blank)),'repeat')
    return rows,reference

def inputs11(c):
    short=c.grid(1,8)
    large=complements()
    require(len(large)==131072 and len(short)==87380,'B11 domain')
    rows=short+large+[(17,0,0),(17,1,1),(17,131071,131071)]
    bad=['1 0','0 0 0','18 0 1','1 0 2','3 8 1','4 1 1 2','1 0 -1','']
    reference=[]
    for n,a,b in rows:
        bits,ok=c.wire(n,a,b)
        label='review' if not ok else ('clear alone'if(n,a,b)==(1,0,1)else'clear paired')
        reference.append(bits+' '+label)
    require(len(rows)+len(bad)==218463,'control count')
    return rows,bad,reference+['invalid']*len(bad)

def checked11(c,rows,replies):
    values=[];seen=hashlib.sha256();pairs=0
    for (n,a,b),answer in zip(rows,replies[:len(rows)],strict=True):
        bits,verdict,*alt=answer.split()
        if verdict=='review':
            require(not alt,'unexpected private reply')
            values.append(bits+' review')
        elif alt==['alone']:
            require(verdict=='clear' and (n,a,b)==(1,0,1),'false exception')
            values.append(bits+' clear alone')
        else:
            x,y=map(int,alt)
            require(verdict=='clear' and (x,y)!=(a,b) and 0<=x<2**n and 0<=y<2**n,'different input')
            require(c.wire(n,x,y)==(bits,True),'invalid witness')
            seen.update((words((n,a,b,x,y))+'\n').encode())
            values.append(bits+' clear paired');pairs+=1
    require(pairs==140912,'missing private reply')
    return values+replies[len(rows):],seen.hexdigest()

def run(b):
    p=here.parent/family[b]
    sys.path.insert(0,str(p))
    import check as c
    require(c.ROOT==p,'reader root')
    if b==10:
        rows,reference=inputs10(c);bad=[];source=c.SOURCE
    else:
        rows,bad,reference=inputs11(c);source=p/'rust/choice.rs'
    requests=list(map(words,rows))+bad
    expected=sequence(zip(requests,reference,strict=True))
    print('STREAM',b,len(requests),len(set(requests)),expected)
    with tempfile.TemporaryDirectory() as folder:
        exe=Path(folder)/'read'
        witnesses=set()
        for level in [0,3]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',source,'-o',exe],timeout=60,check=True)
            for reverse in [False,True]:
                order=requests[::-1] if reverse else requests
                r=subprocess.run([exe],input=('\n'.join(order)+'\n').encode(),capture_output=True,check=True,timeout=60)
                obs=r.stdout.decode('ascii').splitlines()
                if reverse:obs.reverse()
                require(len(obs)==len(requests) and not r.stderr,'framing')
                if b==10:
                    got=[line.split()[1]for line in obs]
                    index=requests.index('4 0 0 2')
                    need='00001'
                    altered='00101'
                else:
                    got,h=checked11(c,rows,obs);witnesses.add(h)
                    index=requests.index('2 3 0')
                    need='01 clear paired';altered='01 clear alone'
                    damage=obs.copy();damage[index]='01 clear 3 0'
                    try:checked11(c,rows,damage)
                    except ValueError as error: require(str(error)=='different input',error)
                    else:raise ValueError('self witness')
                require(got==reference and sequence(zip(requests,got,strict=True))==expected,'mismatch')
                require(got[index]==need,'known row')
                got[index]=altered
                require(next(i for i,z in enumerate(got)if z!=reference[i])==index,'control')
                print('PASS Rust',level,'reverse',reverse,'reject wrong explanation row',index+1)
        if b==11:
            require(len(witnesses)==1,'witness instability')
            print('Private witness digest, 140912 per run',witnesses.pop())
if __name__=='__main__':
    if len(sys.argv)!=2 or sys.argv[1]not in ('10','11'):raise SystemExit('Run groups.py 10 or groups.py 11')
    shared();run(int(sys.argv[1]))
