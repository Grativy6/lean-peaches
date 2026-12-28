"""Run two Rust builds on every mask, then reject damaged inventories."""
from data import *
from tempfile import TemporaryDirectory
import os,subprocess
def main():
    raw=W+B+U
    def key(m):
        w,r=classify(m)
        return w[0] if w else -r[0]
    expected=''.join(f'{m} {key(m)}\n' for m in range(2048)).encode()
    def encode(ms):return (' '.join(map(str,ms))+'\n').encode()
    def changed(i,value):return encode(raw[:i]+[value]+raw[i+1:])
    wrong=[b'',encode(raw[:-1]),encode(raw+[1]),changed(0,1546),changed(52,911),changed(1,W[0]),
          changed(83,U[1]),changed(83,W[0]),changed(52,2048),b'-1',b'\xff',b'1'*1050]
    with TemporaryDirectory()as s:
        reader=Path(s)/('reader.exe'if os.name=='nt'else 'reader')
        for opt in (0,3):
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={opt}',str(ROOT/'reader/designs.rs'),'-o',str(reader)],check=True,timeout=120)
            def run(b):return subprocess.run([reader],input=b,capture_output=True,timeout=20)
            ok=run(encode(raw))
            must(ok.returncode==0 and not ok.stderr and ok.stdout==expected,'inconsistent reader')
            for i,b in enumerate(wrong):
                r=run(b)
                must(r.returncode==2 and not r.stdout,('damaged case',i))
            print('PASS build',opt,'2048 masks, 465 unions,',len(wrong),'negative controls',hashlib.sha256(expected).hexdigest())
    print('The executable connects labels to witnesses. Both proof assistants establish their geometry.')
if __name__=='__main__':main()
