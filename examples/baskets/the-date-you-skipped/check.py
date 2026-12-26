"""Check the printed rival slots against every subset of visible dates."""
from itertools import product,islice
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt):
    src=Path(__file__).resolve().parent/'rust/ledger.rs'
    exe=d/f'reader{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print('ledger.rs',sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies

def tag(n,i,s):
    return [frozenset((i,(i+(1 if b=='1' else -1))%n)) for b in s]

def words(t):
    yield from map(''.join,product('01',repeat=t))

def case(n,t):
    return str(n)+' 1:'+'1'*t+' '+ ' '.join(
        '2:'+'0'*k+'1'+'0'*(t-k-1) for k in range(t))

def run_tests(exes,records):
    it=iter(records)
    count=0
    while batch:=list(islice(it,4096)):
        msgs=[x for x,_ in batch]
        expected=[y for _,y in batch]
        for exe in exes:
            output=call(exe,msgs)
            if output!=expected:
                j=next(k for k,r in enumerate(output) if r!=expected[k])
                raise ValueError((msgs[j],output[j],expected[j]))
        count+=len(batch)
    return count

def complete(t):
    # Index 1 is fixed by rotation. All possible histories at indices 2 and 3.
    choices=[(j,s) for j in (1,2) for s in words(t)]
    args=[f'{j+1}:{s}' for j,s in choices]
    allmask=1<<len(choices)
    lists=[' '.join(token for k,token in enumerate(args) if bits>>k&1) for bits in range(allmask)]
    tally=Counter()
    labels=[tag(3,j,s) for j,s in choices]
    all_obs=(1<<t)-1
    for actual in words(t):
        trace=tag(3,0,actual)
        fit=[sum(1<<k for k,alt in enumerate(labels)
                 if all(alt[l]==trace[l] for l in range(t) if view>>l&1))
             for view in range(1<<t)]
        for bits,msg in enumerate(lists):
            def index(eligible):
                if not eligible:return 0
                before=(eligible & -eligible)-1
                return (before&bits).bit_count()+1
            perfect=fit[all_obs]&bits
            if perfect:
                result='full '+str(index(perfect))
            else:
                covers=[fit[all_obs^(1<<k)]&bits for k in range(t)]
                all_proper=all(v&bits for v in fit[:-1])
                check(bool(all_proper)==all(covers),'maximal views versus every proper view')
                records=[index(v) for v in covers]
                result=('trap ' if all_proper else 'gap ')+' '.join(map(str,records))
                if all_proper:
                    check(len(set(records))==t,'shared record in trap')
                    if t>=3:
                        check(len(set(actual))==1,'changed true direction')
                        expected_j=1 if actual[0]=='1' else 2
                        for a,eligible in enumerate(covers):
                            check(eligible.bit_count()==1,'distinct trace over t positions')
                            j,r=choices[eligible.bit_length()-1]
                            check(j==expected_j and all((r[k]==actual[k])==(a==k)
                                                      for k in range(t)),'defect shape')
            tally[result.split()[0]]+=1
            yield '3 1:'+actual+' '+msg,result
    print('PASS',t,'dates. Every proper view. Menu totals',dict(tally),flush=True)
    check(tally['trap']=={2:352,3:8192}[t],'trap count')

def controls():
    for n in (3,5,17,64):
        for t in (2,3,4,5,17,64,128):
            msg=case(n,t)
            answer='trap '+' '.join(map(str,range(1,t+1)))
            yield msg,answer
            yield msg+' 2:'+'0'*t,f'full {t+1}'
            yield msg+' 1:'+'1'*t,answer
            if t==17:
                for idx in range(1,t+1):
                    missing=msg.split()
                    answer_list=list(range(1,t))
                    answer_list.insert(idx-1,0)
                    del missing[1+idx]
                    yield ' '.join(missing),'gap '+' '.join(map(str,answer_list))
    yield '3 1:000','gap 0 0 0'
    yield '3 1:10 2:00 3:11','trap 2 1'
    yield '5 1:111 2:010 2:100 2:010 2:001','trap 2 1 4'
    yield '5 1:111 5:100 3:010 4:011','gap 0 0 0'
    yield '64 64:111 1:000','full 1'
    yield '3 1:11 '+'2:00 '*4096,'full 1'
    bad=['','1 1:11','65 1:11','3','3 4:11','3 1:0','3 1:00 2:000','3 0:11',
         '3 1:00 2:00 2:9','3 1:0x01','3 1:11 2:００','3 01:10',
         '3 1:'+'1'*129,'3 1:11 '+'2:00 '*4097,'3 1:01 2::00','03 1:11']
    for x in bad:yield x,'invalid'

if __name__=='__main__':
    with TemporaryDirectory() as td:
        exes=[build(Path(td),k) for k in (0,3)]
        count=run_tests(exes,controls())
        print('PASS',count,'extra cases, including 16 invalid cases, deleted rivals, duplicate receipts and endpoint wraparound.')
        for t in (2,3):
            z=run_tests(exes,complete(t))
            check(z==2**(t+2*2**t),'full mask count')
            count+=z
        print('PASS',count,'cases per build.')
        print('17-date witness',call(exes[0],[case(5,17)])[0])
