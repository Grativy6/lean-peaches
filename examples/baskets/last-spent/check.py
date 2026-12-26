"""Enumerate bit sources, then check the new witness with the earlier Rust reader."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import require,ROOT,digest

OLD_READER='810f293c149c3782a7cabb1e9465b6458324bfbb3e29cc249e6fe7aecbdbbc47'


def encoded(row):
    reverse=row[::-1]
    flags=int(''.join(str(int(v=='1')) for v in reverse) or '0',2)
    low=int(reverse.replace('1','').replace('2','1') or '0',2)
    bank=row.count('1')%2
    return flags,(bank<<len(row))+low


def edits(n):
    for digits in product('012',repeat=n):
        row=''.join(digits)
        for i,v in enumerate(row):
            if v!='2':
                yield row,i,row[:i]+str(int(v)+1)+row[i+1:]


def wires(a,b,n):
    opts=[{(a>>k)&1,(b>>k)&1} for k in range(n+1)]
    for s in product(*opts):
        yield sum(2**k*v for k,v in enumerate(s))


def verify_all(n):
    complete={encoded(''.join(ds)):''.join(ds) for ds in product('012',repeat=n)}
    require(len(complete)==3**n,'collision')
    outcomes={}
    markers=set()
    cross=0
    for a,i,b in edits(n):
        (f,x),(g,y)=encoded(a),encoded(b)
        bad=set()
        for old,tag in product((f,g),wires(x,y,n)):
            cross+=1
            decoded=complete.get((old,tag))
            if decoded and decoded not in (a,b):bad.add(decoded)
        expected=(a[i]=='0' and '2' not in a[i+1:])
        require((not bad)==expected,('wrong rule',a,i,b,bad))
        if not bad:
            marker=a[:i]+'2'+a[i+1:]
            require(marker not in markers and marker.rindex('2')==i,'not unique')
            markers.add(marker)
        outcomes[a,i]=bad
    require(markers=={r for r in complete.values() if '2' in r},'missing marker')
    require(len(markers)==3**n-2**n,'count')
    require(len(outcomes)==(2*n*3**(n-1) if n else 0),'step count')
    print('n',n,'increments',len(outcomes),'raw wire images',cross,
          'robust',len(markers),'vulnerable',len(outcomes)-len(markers))
    return outcomes


def native(cases):
    src=ROOT/'rust'
    require(digest(src/'desk.rs')==OLD_READER,'old reader changed')
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),'reader',OLD_READER)
    print('witness',digest(src/'witness.rs'))
    malformed=['0 1','2 0','0000 0 x','01a 0','0 -1','0'*18+' 0','','1']
    queries=[f'{r} {i}' for r,i in cases]+malformed
    def send(bin_path,lines):
        r=subprocess.run([bin_path],input='\n'.join(lines)+'\n',capture_output=True,
                         text=True,check=True,timeout=45)
        require(not r.stderr and len(r.stdout.splitlines())==len(lines),'native record count')
        return r.stdout.splitlines()
    with TemporaryDirectory() as td:
        for level in [0,3]:
            for name in ['witness','desk']:
                subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                                str(src/(name+'.rs')),'-o',str(Path(td)/name)],check=True,timeout=45)
            predictions=send(Path(td)/'witness',queries)
            require(predictions[-len(malformed):]==['invalid']*len(malformed),'bad input')
            images=[]
            records=[]
            for (a,i),line in zip(cases,predictions):
                bad=cases[a,i]
                if line=='robust':
                    require(not bad,'missed example')
                    continue
                kind,n,flags,tag=line.split()
                f,m=int(flags),int(tag)
                b=a[:i]+str(int(a[i])+1)+a[i+1:]
                (u,x),(v,y)=encoded(a),encoded(b)
                require(kind=='C' and int(n)==len(a) and f in (u,v) and ((m^x)&(m^y))==0,
                        'not a possible mixture')
                images.append(line)
                records.append((a,i,b,f,m,bad))
            replies=send(Path(td)/'desk',images)
            for result,(a,i,b,f,m,bad) in zip(replies,records):
                require(result in bad and encoded(result)==(f,m) and result not in (a,b),'witness failed')
            print('PASS Rust opt-level',level,len(cases),'valid updates,',len(images),
                  'third ledgers read back,',len(malformed),'invalid requests.')
    require(cases['01',0]==set() and cases['02',0] and not cases['20',1],'order control')
    print('CONTROL a first visit in 02 can fail. Swapping the key order gives a robust first visit in 20.')


if __name__=='__main__':
    cases={}
    for n in range(8):cases.update(verify_all(n))
    native(cases)
    n=17
    print('Arithmetic from count laws only. No 17-key enumeration.')
    print(n,'keys',2*n*3**(n-1),'possible increments',3**n-2**n,'robust')
