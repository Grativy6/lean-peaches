"""The prior catalog supplies the inputs. Compare all raw mixtures with a closed formula."""
from itertools import product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import ROOT,digest,require

PRIOR='c5a4b0cdc50c05c06972fd2ace33208e5f12d04125f62acf927b396340bd4c54'


def cases():
    return [(a,b,c,9-a-b-c) for a in range(10) for b in range(10-a) for c in range(10-a-b)]


def lower(x,y):
    return tuple(min(i,j) for i,j in zip(x,y))


def upper(x,y):
    return tuple(max(i,j) for i,j in zip(x,y))


def reference(x,y):
    mid=lower(x,y)
    peak=sum(upper(x,y))
    loss=sum(abs(i-j) for i,j in zip(x,y))
    require(loss==2*(9-sum(mid))==2*(peak-9),'imbalance')
    require((peak==9)==(x==y),'wrong equality')
    swings=[j-i for i,j in zip(x,y)]
    deltas=[sum(v) for v in product(*[(0,k) for k in swings])]
    require(peak==9+max(deltas),'peak')
    failures=sum(1 for d in deltas if d>0)
    valid=prod(i+1 for i in mid)
    blocked=prod(i+1 for i in x)-valid
    token=','.join(map(str,mid))
    return f'{token} {peak} 9 9 {failures} {valid} {blocked}'


def native(pairs):
    root=ROOT/'rust'
    require(digest(root/'catalog.rs')==PRIOR,'catalog changed')
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),'prior',PRIOR)
    print('New simulator',digest(root/'transition.rs'))
    bad=['','1 2 3 4 4 3 2 1','0 9 0 0 9 0 0','0 9 0 0 9 0 0 0 1','10 0 0 0 9 0 0 0','0 0 0 9 0 9 -2 2']
    expected=[reference(x,y) for x,y in pairs]
    messages=[' '.join(map(str,x+y)) for x,y in pairs]+bad
    valid=sum(int(line.split()[-2]) for line in expected)
    blocked=sum(int(line.split()[-1]) for line in expected)
    print('Spent histories compatible',valid,'blocked',blocked,'total',valid+blocked)
    print('Over-cap version masks',sum(int(line.split()[4]) for line in expected),'of',16*len(pairs))
    print('Aggregate intermediate capacity held',sum(int(line.split()[1])-9 for line in expected))
    with TemporaryDirectory() as td:
        for opt in [0,3]:
            for name in ['catalog','transition']:
                subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                                str(root/(name+'.rs')),'-o',str(Path(td)/name)],check=True,timeout=45)
            def run(exe,rows):
                p=subprocess.run([Path(td)/exe],input='\n'.join(rows)+'\n',text=True,capture_output=True,
                                 check=True,timeout=55)
                require(not p.stderr,'unexpected diagnostics')
                return p.stdout.splitlines()
            records=run('catalog',[f'plan 4 9 {k}' for k in range(220)])
            require([tuple(map(int,s.split(','))) for s in records]==cases(),'index disagreement')
            replies=run('transition',messages)
            require(replies==expected+['invalid']*len(bad),'wrong transition')
            print('PASS Rust opt-level',opt,len(pairs),'pairs,',len(bad),'bad inputs and all prior plan IDs.')


if __name__=='__main__':
    plans=cases()
    require(len(plans)==220 and plans[17]==(0,1,7,1),'catalog')
    target=plans.index((1,1,6,1))
    print('Plan 17 to plan',target,reference(plans[17],plans[target]))
    native(list(product(plans,repeat=2)))
    print('CONTROL stale C=7 and new A=1 would permit ten total. The intermediate (0,1,6,1) holds one.')
    print('CONTROL with seven already spent at C the new plan cannot be honored as written.')
