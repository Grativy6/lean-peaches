"""Check all 44 interior allowances and their neighbours by two independent
full walks, then compare the pruned walk. The original branch survey keeps
its 4096 guard on disk. Only the in-memory test build raises it to 6107.
The highest bit stays at position 12, the same as at 4096.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json,sys,subprocess
import prune,local

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'interval-check.json'
DISKS=HERE/'disks.cpp'
SURVEY=HERE.parent/'claim-window-roots/survey.cpp'
FIRST,LAST=6062,6107


def require(test,why):
    if not test:raise ArithmeticError(why)


def digest(s):return sha256(s).hexdigest()


def run(text,path):
    subprocess.run(['g++','-std=c++20','-O3','-x','c++','-','-o',str(path)],input=text,check=True,
                   timeout=90)
    out=subprocess.run([str(path),str(FIRST),str(LAST)],check=True,capture_output=True,timeout=360)
    return [[[int(z) for z in line.split()] for line in data.splitlines()] for data in [out.stdout,out.stderr]]


def audit():
    original=SURVEY.read_bytes()
    guard=b'constexpr unsigned limit = 4096;'
    require(original.count(guard)==1 and LAST.bit_length()==(4096).bit_length(),'survey limit')
    code=original.replace(guard,b'constexpr unsigned limit = 6107;')
    with TemporaryDirectory(prefix='interval-',dir=R) as tmp:
        disk,drops=run(DISKS.read_bytes(),Path(tmp)/'degrees')
        branch,errors=run(code,Path(tmp)/'forest')
    require(not errors and len(disk)==len(branch)==LAST-FIRST+1,'incomplete rows')
    require([z[:4] for z in drops]==[[6062,10,7,2],[6107,10,7,2]],'degrees changed')
    data=[]
    for k,left,right in zip(range(FIRST,LAST+1),disk,branch):
        require(len(left)==6 and len(right)==5 and left[0]==right[0]==k and right[3]==0,'unresolved')
        third=prune.run(k,120)
        expected=k-2*int(k in (FIRST,LAST))
        require(left[1]==right[1]==third['distinct']==expected,(k,left,right,third))
        require(third['losses']==[r[1:4] for r in drops if r[0]==k],'different drop')
        data.append([k,expected,left[2],left[3],right[2],right[3],right[4],third['visited']])
    files=[Path(__file__),DISKS,SURVEY,Path(prune.__file__),Path(local.__file__)]
    return dict(scope='Finite evidence only. Branch guard raised to 6107 in memory. Same floor(log2 k) as 4096.',
                columns=['k','distinct','degreeVisits','maxDepth','forestVisits','unresolved','maxOrder','prunedVisits'],
                data=data,drops=drops,interior=LAST-FIRST-1,compiledSurvey=digest(code),
                sha256={str(f.relative_to(HERE.parents[1])):digest(f.read_bytes()) for f in files})


if __name__=='__main__':
    result=audit()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:require(json.loads(OUT.read_bytes())==result,'record changed')
    else:require(sys.argv[1:]==['--probe'],'usage')
    print('44 full interior counts. Endpoints',result['drops'])
    print('Visits and maximum depth/order',[fn(r[i] for r in result['data']) for i,fn in
          [(2,sum),(3,max),(4,sum),(5,sum),(6,max),(7,sum)]])
