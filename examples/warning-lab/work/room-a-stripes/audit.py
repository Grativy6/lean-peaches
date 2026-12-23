"""Run only local sources. No external packages, downloads, or discarded incomplete rows."""
from pathlib import Path
from collections import Counter
import json, tempfile, subprocess, sys
from local import Census


HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'claim-window-roots'
OUT=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
def require(ok,msg):
    if not ok:raise ArithmeticError(msg)
def rows(data):
    return [list(map(int,line.split())) for line in data.decode().splitlines()]

def main():
    initial=rows((BASE/'census.txt').read_bytes())
    html=(BASE/'index.html').read_text()
    displayed,_=json.JSONDecoder().raw_decode(html.split('const census=')[1])
    require(initial==displayed,'reader mismatch')
    require([r[0] for r in initial]==list(range(2,2049)) and
            all(len(r)==5 and r[3]==0 for r in initial),'incomplete input')
    with tempfile.TemporaryDirectory(prefix='stripe-replay-') as t:
        bin=Path(t)/'disks'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++20',
                        HERE/'disks.cpp','-o',bin],check=True,timeout=50)
        result=subprocess.run([bin,'2','2048'],capture_output=True,timeout=60,check=True)
        require(result.stdout==(OUT/'counts.txt').read_bytes(),'different local counts')
        require(result.stderr==(OUT/'losses.txt').read_bytes(),'different loss locations')
    second=rows(result.stdout)
    lost=rows(result.stderr)
    require([row[:2] for row in initial]==[row[:2] for row in second],'count mismatch')
    require(all(len(t)==6 and t[2]>0 and t[3]<=62 and t[4]<64 for t in second),'bounds')
    total=Counter()
    for k,a,d,drop,P,X,Y,m,u,v,L,A,B in lost:
        require(drop==P-X-Y==1+L-A-B==2 and 0<=a<2**d,'bad drop')
        total[k]+=drop
    require(all(k-c==total[k] for k,c,*_ in second),'missing loss')
    mistaken=[k for k,r,*_ in second if (k%32 in [14,27])!=(k!=r)]
    require(mistaken==[29,59,590,955,1012,1053,1083,1979,2036],'classification drift')
    require(len(lost)==len(total)==127,'loss count')
    print('PASS all',len(initial),'rows and page,',sum(r[2] for r in second),'nodes')
    print('Failures of mod 32:',mistaken)
    print('Losing splits:',sorted(Counter((a,d) for _,a,d,*_ in lost).items()))
    # Independent Python implementation rechecks every positive loss and each of
    # the nine misclassifications. The direct transform in integer.py also checks
    # every visited disk through k=128 by expanding the original F.
    extra=set(mistaken)|set(total)|{1,2,3,4,2047,2048}
    for k in sorted(extra):
        scan=Census(k,72)
        count=scan.count()
        require(count==k-total[k],('Python',k))
        if k>1:
            line=second[k-2]
            require((scan.nodes,scan.top,scan.widest)==(line[2],line[4],line[5]),('shape',k))
    print('PASS',len(extra),'Python counts using 72-bit arithmetic.')
    try:
        Census(3,2).count()
        raise ArithmeticError('low precision should have refused')
    except ArithmeticError as e:
        require('precision' in str(e),str(e))
    print('PASS insufficient precision refused.')
    for script in ['certificate.py','integer.py','lift.py']:
        subprocess.run([sys.executable,'-B',HERE/script],check=True,timeout=100)

if __name__=='__main__':main()
