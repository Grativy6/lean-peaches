"""Brute force all complete and partial three-receipt rules. Compare the actual Rust lines."""
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess
from verify import ROOT,require,digest


def all_rules(n):
    V=range(2**n)
    counts=[v.bit_count() for v in V]
    for a in product(*(range(c+1) for c in counts)):
        # Exact shared decisions force B. Test the operational mismatch bound directly.
        b=[c-p for c,p in zip(counts,a)]
        if all(a[x]+b[y] <= (x|y).bit_count() for x,y in product(V,repeat=2)):
            yield a


def partial(n):
    for case in product(*(range(-1,x.bit_count()+1) for x in range(2**n))):
        yield tuple((i,v) for i,v in enumerate(case) if v>=0)


def fits(rules,notes):
    return [r for r in rules if all(r[i]==v for i,v in notes)]


def message(n,notes,q):
    return ' '.join([str(n),str(q),*(f'{x}={a}' for x,a in notes)])


def sample(n,examples):
    rules=list(all_rules(n))
    report=Counter()
    rows=[]
    checks=[]
    for ledger in examples:
        found=fits(rules,ledger)
        report['consistent' if found else 'inconsistent']+=1
        if found:
            require(tuple(map(min,zip(*found))) in found,'lower not realizable')
            require(tuple(map(max,zip(*found))) in found,'upper not realizable')
        for q in range(2**n):
            values={a[q] for a in found}
            if values:
                require(values==set(range(min(values),max(values)+1)),'skipped value')
                report['forced' if len(values)==1 else 'open']+=1
            rows.append(message(n,ledger,q))
            checks.append((ledger,q,values))
    print(n,'receipts,',len(rules),'complete rules,',len(rows),'queries',sorted(report.items()))
    return rows,checks


def check_one(text,expected):
    ledger,q,values=expected
    fields=text.split()
    if values:
        want=['forced' if len(values)==1 else 'open',str(min(values)),str(max(values))]
        require(fields==want,(want,fields,q))
    elif fields[0]=='capacity':
        x,a=ledger[int(fields[1])]
        require(a>x.bit_count(),'spurious capacity')
    else:
        require(fields[0]=='conflict' and len(fields)==6,'no receipt for conflict')
        i,j,intersection,low,high=map(int,fields[1:])
        x,a=ledger[i]
        y,b=ledger[j]
        require(intersection==x&y and low==a-(x&~y).bit_count() and high==b and low>high,
                'bad intersection witness')


def native(rows,checks):
    src=ROOT/'rust/table.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    bad=['','18 0','3 8','3 1 8=0','3 2 1','3 2 1=-1','3 2 1=1=1','3 2 '+'1=0 '*257]
    data='\n'.join(rows+bad)+'\n'
    with TemporaryDirectory() as td:
        exe=Path(td)/'table'
        for opt in [0,3]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',
                            str(src),'-o',str(exe)],check=True,timeout=45)
            p=subprocess.run([exe],input=data,text=True,capture_output=True,timeout=65,check=True)
            lines=p.stdout.splitlines()
            require(not p.stderr and len(lines)==len(checks)+len(bad),'outputs')
            require(lines[len(rows):]==['invalid']*len(bad),'input control')
            for line,expected in zip(lines,checks):check_one(line,expected)
            print('PASS Rust opt-level',opt,len(lines),'reports. Checked every interval and conflict certificate.')


if __name__=='__main__':
    messages,expected=[],[]
    for n in range(4):
        rows,checks=sample(n,partial(n))
        messages+=rows
        expected+=checks
    rows,checks=sample(3,[((3,2),(3,2)),((3,2),(3,1)),((1,2),),((6,0),(3,2))])
    native(messages+rows,expected+checks)
    print('CONTROL 3 2 3=2 6=0 has no completion. On the intersection mask 2, A must get both at least 1 and at most 0.')
