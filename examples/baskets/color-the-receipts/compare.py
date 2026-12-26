"""Compare three enumerations. The original desks program knows no color rule."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from verify import require,digest,ROOT
from check import enumerate_cube,adjacent_control


def native():
    require(digest(ROOT/'rust/desks.rs')=='a9acef700ea5f2eb869b760a59f96394cf6c548978c8c0baa7a39d1761db69ef','policy reader changed')
    print(subprocess.check_output(['rustc','--version'],text=True).strip())
    cases=''.join(f'count {n}\n' for n in range(6))
    print('desks.rs',digest(ROOT/'rust/desks.rs'))
    print('colors.rs',digest(ROOT/'rust/colors.rs'))
    comparisons=[]
    with TemporaryDirectory() as td:
        for opt in [0,3]:
            for name in ['desks','colors']:
                exe=Path(td)/name
                subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                                str(ROOT/'rust'/(name+'.rs')),'-o',str(exe)],check=True,timeout=40)
            def compute(name,rows):
                c=subprocess.run([Path(td)/name],text=True,input=rows,check=True,timeout=90,capture_output=True)
                require(not c.stderr,'diagnostic')
                return c.stdout.splitlines()
            hist=[list(map(int,s.split(','))) for s in compute('desks',cases)]
            colors=[tuple(map(int,s.split())) for s in compute('colors','')]
            require(len(hist)==6 and colors==[(n,sum(h)) for n,h in enumerate(hist)],'count mismatch')
            print('PASS Rust opt-level',opt,'policy increments vs even-color completion',colors)
            comparisons.append(hist)
    require(comparisons[0]==comparisons[1],'Rust build disagreement')
    return comparisons[0]


if __name__=='__main__':
    adjacent_control()
    answers=native()
    for n,h in enumerate(answers):
        # Third route enumerates all proper colorings without looking at allocations until complete.
        measured=enumerate_cube(n)
        require(measured==h,('recovered grant histogram differs',n))
        print('PASS',n,'dimensions. Final allocations to A, from zero through full',h,'sum',sum(h))
