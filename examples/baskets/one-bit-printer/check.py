"""Independent transducer enumeration and direct execution. Python 3.11+."""
from pathlib import Path
from itertools import product
from collections import Counter
from tempfile import TemporaryDirectory
import os,subprocess
ROOT=Path(__file__).resolve().parent
if not __debug__:raise SystemExit('Keep assertions enabled.')


def histories(n):
    def descend(word):
        for i in range(n):
            if word.count(i)<2:
                nxt=word+(i,)
                yield nxt
                yield from descend(nxt)
    yield from descend(())


def coherent(tape,out):
    return all(len({v for x,v in zip(tape,out) if x==i})==tape.count(i) for i in set(tape))


def correct(table,xs):
    state,output=0,[]
    for i in xs:
        symbol=table[2*state+i]
        output.append(symbol%2)
        state=symbol//2
    return coherent(xs,output)


def search():
    # A machine with fewer states can be embedded by padding. Initial state
    # can be renamed 0. Each of six entries chooses a bit and one of 3 states.
    short=[(0,0),(1,1)]
    terms=list(histories(2))
    seen=passes=complete=0
    for table in product(range(6),repeat=6):
        seen+=1
        if all(correct(table,w) for w in short):
            passes+=1
            if all(correct(table,w) for w in terms):
                complete+=1
    print('2 wordings, 3 states,',seen,'machines.',passes,'pass AA and BB.',complete,'pass all',len(terms),'nonempty histories.')
    assert seen==46656 and passes>0 and complete==0


def predict(xs):
    out=''.join(str(xs[:i].count(x)) for i,x in enumerate(xs))
    phase=sum((xs.count(j)%2)<<j for j in range(17))
    distinct=list(dict.fromkeys(xs))
    def next_bit(j):
        if j in distinct:return (distinct.index(j)+1)%2
        return len(distinct)%2
    shifting=''.join(str((distinct.index(x)+xs[:i].count(x))%2) for i,x in enumerate(xs))
    signal=sum(next_bit(j)<<j for j in range(17))
    return out,phase,shifting,signal


def rust(words):
    print(subprocess.check_output(['rustc','--version'],text=True).strip())
    src=ROOT/'rust/printer.rs'
    with TemporaryDirectory() as folder:
        exe=Path(folder)/('printer.exe' if os.name=='nt' else 'printer')
        raw=''.join(' '.join(map(str,w))+'\n' for w in words)
        for opt in [[],['-O']]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings',*opt,str(src),'-o',str(exe)],
                           check=True,timeout=60)
            p=subprocess.run([str(exe)],input=raw,text=True,capture_output=True,check=True,timeout=60)
            if not opt:print(p.stderr.strip())
            rows=p.stdout.splitlines()
            assert len(rows)==len(words)
            for xs,observed in zip(words,rows):
                a,b,c,d=observed.split()
                assert (a,int(b),c,int(d))==predict(xs),xs
                assert coherent(xs,a) and coherent(xs,c)
            print('PASS',len(rows),'streams and their final answer profiles,',('optimized' if opt else 'debug'))


if __name__=='__main__':
    search()
    small=list(histories(4))
    repeats=[(i,j,i) for i,j in product(range(17),repeat=2) if i!=j]+[(i,i) for i in range(17)]
    print('4-word histories',len(small),'direct 17-key repeats and sandwiches',len(repeats))
    words=sorted(set(small+repeats))
    rust(words)
