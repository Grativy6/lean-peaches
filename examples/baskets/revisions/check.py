"""Independent checks of the offer model. No dependencies outside standard Python and rustc."""
import argparse, itertools, os, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Keep assertions on.')


def minimum(seq,d):
    # Count the busiest text in the last d+1 issued versions at each position.
    window=[]
    worst=0
    for x in seq:
        window.append(x)
        if len(window)>d+1:window.pop(0)
        worst=max(worst,window.count(x))
    return worst


def lowest_by_search(seq,d):
    # Ask directly whether every equal-text pair live at the same time is separated.
    n=len(seq)
    earlier=[[i for i in range(j) if seq[i]==seq[j] and j-i<=d] for j in range(n)]
    def try_more(k,used):
        if len(used)==n:return True
        blocked={used[i] for i in earlier[len(used)]}
        return any(try_more(k,used+[q]) for q in range(k) if q not in blocked)
    return next(k for k in range(n+1) if try_more(k,[]))


def marks(seq,d,k):
    # A literal prefix count, distinct from the streaming implementation.
    out=[]
    for j,x in enumerate(seq):
        value=seq[:j].count(x)%k
        if any(seq[i]==x and out[i]==str(value) and j-i<=d for i in range(j)):
            out.append('X')
            break
        out.append(str(value))
    return ' '.join(out)


def same_class():
    yield ()
    for n in range(1,9):
        yield from itertools.product(range(2),repeat=n)
        if n<=6:
            for row in itertools.product(range(3),repeat=n):
                if 2 in row:yield row


def suite():
    lines,targets=[],[]
    count=0
    for x in same_class():
        for d in range(len(x)+1):
            count+=1
            a=minimum(x,d)
            assert a==lowest_by_search(x,d),(x,d,a)
            for k in sorted({1,2,3,max(1,a-1),max(1,a),len(x)+1}):
                mark=marks(x,d,k)
                assert ('X' in mark)==(a>k)
                lines.append(' '.join(map(str,(d,k,*x))))
                targets.append(mark)
    print('PASS',count,'schedules with age bounds. Full search for fewer marks agrees with peak multiplicity.')
    # Every choice of two positions for a repeated text. Other texts unique.
    total=0
    for i,j in itertools.combinations(range(17),2):
        x=tuple(0 if t in (i,j) else t+1 for t in range(17))
        result=marks(x,16,2)
        assert result.split()[i]=='0' and result.split()[j]=='1'
        lines.append('16 2 '+' '.join(map(str,x)))
        targets.append(result); total+=1
    print('PASS',total,'placements of two identical texts among seventeen versions.')
    return lines,targets


def rust(lines,targets):
    print(subprocess.check_output(['rustc','--version'],text=True).strip())
    src=ROOT/'rust'
    with TemporaryDirectory() as folder:
        dest=Path(folder)
        def build(*args):
            return subprocess.run(['rustc','--edition','2021',*args],cwd=src,capture_output=True,
                                  text=True,timeout=45)
        lib=dest/'liboffer.rlib'
        r=build('-D','warnings','--crate-type=lib','--crate-name','offer','offer.rs','-o',str(lib))
        assert r.returncode==0,r.stderr
        exe=dest/('exercise.exe' if os.name=='nt' else 'exercise')
        args=['--extern','offer='+str(lib),'-o',str(exe)]
        for name,code in [('cross_scope','E0521'),('same_role','E0308'),('twice','E0382')]:
            r=build(name+'.rs',*args)
            assert r.returncode!=0 and ('error['+code+']') in r.stderr,r.stderr[:500]
            print('REJECT',name,code)
        for opt in ([],['-O']):
            r=build('run.rs','-D','warnings',*opt,*args)
            assert r.returncode==0,r.stderr
            r=subprocess.run([str(exe)],input='\n'.join(lines)+'\n',capture_output=True,text=True,
                             check=True,timeout=45)
            assert r.stdout.splitlines()==targets,'Rust results differ'
            print('PASS',len(lines),'Rust streams',('optimized' if opt else 'debug'), flush=True)
            if not opt:print(r.stderr.strip())


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--rust',action='store_true')
    args=parser.parse_args()
    xs,ys=suite()
    if args.rust:rust(xs,ys)
