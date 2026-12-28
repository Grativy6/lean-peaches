"""Independent affine chart in Rust, compared with the line-pair reader.
The exhaustive part fixes the first, second, fourth and fifth ticks.
"""
from data import ROOT,require,readings,certify,pattern,kind,exactfit,times,witnesses,perturbed,ORIGINAL,PLAN
from early import slip
from tempfile import TemporaryDirectory
from pathlib import Path
import os,subprocess,json,hashlib

def read(programs,raw,valid=True):
    pairs=[]
    for p in programs:
        result=subprocess.run([p],input=raw,capture_output=True,timeout=15)
        require(result.returncode==(0 if valid else 2),(p,result.stderr[:125]))
        pairs.append((result.stdout,result.stderr))
    require(pairs[0]==pairs[1],'optimization drift')
    return pairs[0][0].decode('ascii').splitlines()

def encode(points):return ''.join(f'{x},{y}\n' for x,y in points).encode()
def main():
    with TemporaryDirectory() as temp:
        programs=[]
        for level in ['debug','release']:
            cmd=['cargo','build','--locked','--offline','--quiet','--target-dir',temp]
            if level=='release':cmd.append('--release')
            env=dict(os.environ,RUSTFLAGS='-Dwarnings -C overflow-checks=true',CARGO_BUILD_JOBS='2')
            subprocess.run(cmd,cwd=ROOT/'reader',check=True,timeout=140,env=env)
            programs.append(Path(temp)/level/('five-boxes'+('.exe' if os.name=='nt' else '')))
        stream=hashlib.sha256()
        def trial(points):
            report,letters=read(programs,encode(points))
            center,*counts=map(int,report.split())
            require('HEPD'[center]==kind(points)==exactfit(points),'center')
            direct=pattern(points)
            require(letters==direct and len(letters)==1024,'pattern disagreement')
            require([direct.count(c) for c in 'HEPD']==counts,'counts')
            stream.update(letters.encode())
            return counts
        def compare(center,counts):
            print(center,'H E P D',*counts)
        ui=json.loads((ROOT/'examples/scan.json').read_text())['scan']
        require(len(ui)==702,'coverage')
        for m in range(126,828):
            p=readings(times(m))
            h,e,bad,flag=ui[m-126]
            counts=trial(p)
            require(counts[:2]==[h,e] and sum(counts[2:])==bad and flag==int(certify(times(m))[0]),'row table')
            if m in [421,443,444,445,447,495,537]:compare('middle '+str(m),counts)
        print('PASS each of 718,848 corner labels for the 702 schedules in both builds',stream.hexdigest())
        for tag,p in [('old',readings(ORIGINAL)),('early',slip()),('ten',readings(PLAN,10)),('finer',readings(PLAN,12))]:
            counts=trial(p)
            compare(tag,counts)
            require(counts==trial(p[::-1]),'reversal')
        for points in [*witnesses(),*perturbed(445)]:
            report,_=read(programs,encode(points))
            require('HEPD'[int(report.split()[0])]==exactfit(points),'independent witness type')
        for bad in [b'',b'a,4',b'1,2,3',b'\xff',b'0,0\n'*6,b' '*513,b'1000000000000000001,0\n'+b'0,0\n'*4]:
            read(programs,bad,False)
        print('PASS four other inputs in two orders, witness conics, seven invalid input controls per build.')
        print('The schedule proof covers all real interiors separately.')
if __name__=='__main__':main()
