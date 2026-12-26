"""Stress the manifest reader and measure the cost of trusting a selector."""
from census import ask, candidate, check, compile_reader, policies
from itertools import combinations, islice
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter

def absent(n,i):
    return [(1<<i)|(1<<j) for j in range(n) if i!=j]

def request(n,i,j=None,value=None):
    msg='shortest '+str(n)+' '+','.join(map(str,absent(n,i)))
    return msg if j is None else f'{msg} {j} {value}'

def inverted(reader,n,i):
    return ask(reader,[request(n,i)])[0].split()

def fixtures(exe,selector,witness):
    messages={}
    def put(msg,tables):
        reply=' '.join(sorted(tables))
        check(messages.setdefault(msg,reply)==reply,'ambiguous oracle')
    for n in range(2,10):
        for i in range(n):
            rows={candidate(n,i,b) for b in (False,True)}
            put(request(n,i),rows)
            put('shortest '+str(n)+' '+','.join(map(str,reversed(absent(n,i)))),rows)
            for j in range(n):
                for v in (0,1):
                    put(request(n,i,j,v),{row for row in rows if int(row[1<<j])==v})
    valid=len(messages)
    # Try every purported set of n - 1 distinct pairs up to six, including
    # triangles and mixtures with no common receipt.
    for n in range(2,7):
        pairs=[x for x in range(1<<n) if x.bit_count()==2]
        for masks in combinations(pairs,n-1):
            s='shortest '+str(n)+' '+','.join(map(str,masks))
            matches={i for i in range(n) if set(masks)==set(absent(n,i))}
            put(s,{candidate(n,i,b) for i in matches for b in (False,True)} if matches else ['invalid'])
    bad=['','shortest','2 3','unsigned 5 3,5,9,17','shortest 1 1','shortest 10 3',
         'shortest 2 3,','shortest 2 0','shortest 2 03','shortest -2 3','shortest 2 1',
         'shortest 2 3 2 1','shortest 2 3 0 2','shortest 2 3 0','shortest 2 3 0 0 0',
         'shortest 2 3 1 -1','shortest 2 3 1 ٠','shortest 2 3 01 0','shortest 3 3,3',
         'shortest 3 3,9','shortest 3 3,5,6','shortest 4 3,5','shortest 5 3,5,9,25',
         'shortest 5 3,5,9,17 00 0','shortest 9 3,5,9,17,33,65,129,513']
    for s in bad:put(s,['invalid'])
    all_rows={}
    for s,reply in zip(messages,ask(exe,list(messages)),strict=True):
        check(messages[s]==reply,(s,reply))
        if reply=='invalid':continue
        _,n,omit,*_=s.split()
        for row in reply.split():
            all_rows[row]=(int(n),set(map(int,omit.split(','))))
    check(len(all_rows)==sum(2*n for n in range(2,10))-2,'count')
    for row,sig,cert in zip(all_rows,ask(selector,list(all_rows)),ask(witness,list(all_rows)),strict=True):
        n,omit=all_rows[row]
        check({i for i,x in enumerate(sig) if x=='.'}==omit|{0},'row selector')
        check(cert.split()[0]==str(2**n-n),'independent size check')
    print('PASS',len(all_rows),'policies,',valid,'canonical/reversed/query cases,',
          sum(v=='invalid' for v in messages.values()),'rejects,',len(messages),'messages in total.')
    return messages

def disclosure(reader,selector,n):
    # Independently classify all tables that could have produced the same
    # observed subset. The receiver sees just labels, then singleton 0 worth 1.
    omit=absent(n,0)
    seen=Counter()
    counts=Counter()
    example=None
    it=policies(n)
    reconstructed=set(inverted(reader,n,0))
    while batch:=list(islice(it,16384)):
        for row,flags in zip(batch,ask(selector,batch),strict=True):
            check(flags!='invalid','coloring rejected')
            # Derive necessity of a given missing pair from all adjacent grants.
            for v in omit:
                one=any(int(row[v^(1<<k)])-int(row[v])==int(not (v>>k&1)) for k in range(n))
                other=any(int(row[v^(1<<k)])-int(row[v])==-int(v>>k&1) for k in range(n))
                check((one and other)==(flags[v]=='.'),'pair necessity')
            positions=flags.count('.')-1
            counts[0]+=1
            counts[1]+=int(positions>=n-1)
            counts[2]+=int(positions==n-1)
            enough=all(flags[v]=='.' for v in omit)
            shortest=enough and flags.count('.')==n
            check((row in reconstructed)==shortest,'reconstruction versus census')
            if enough and not shortest and row[1]=='1':example=row
            for claim,fit in enumerate([True,enough,shortest]):
                if fit:
                    seen[claim,0]+=1
                    if row[1]=='1':seen[claim,1]+=1
    check(counts[1]==counts[0]-2 and counts[2]==(2 if n==2 else 2*n),'counts')
    print('n',n,'only the size known',*[counts[k] for k in range(3)])
    check(all(seen[k,0]==2*seen[k,1] for k in range(3)),'desk exchange')
    check(seen[2,0]==2 and (example is None)==(n==2),'scope control')
    # Even a top policy can ship these labels when adequacy is not required.
    full=''.join(str((x.bit_count()+1)//2) for x in range(2**n))
    check(full[1]=='1' and full not in reconstructed and
          ask(selector,[full])[0].count('.')==1,'neutral shipment')
    print('n',n,'labels / after grant',*[f'{seen[k,0]}/{seen[k,1]}' for k in range(3)],
          'adequate extra',example or 'none','arbitrary extra',full,flush=True)
    return seen

if __name__=='__main__':
    with TemporaryDirectory() as td:
        directory=Path(td)
        selector=compile_reader(directory,'select.rs',3)
        roof=compile_reader(directory,'roof.rs',3)
        samples=[]
        for level in (0,3):
            r=compile_reader(directory,'fingerprint.rs',level)
            samples.append(fixtures(r,selector,roof))
        check(samples[0]==samples[1],'builds')
        print('Labels held fixed. Columns: unpromised, sufficient, shortest.')
        for n in range(2,6):disclosure(r,selector,n)
