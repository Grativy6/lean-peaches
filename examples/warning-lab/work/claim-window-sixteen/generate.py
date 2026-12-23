"""Reconstruct the low digits used in the Lean certificates."""
from pathlib import Path
import math,re,sys,json
from seeds import roots,P,ev,total
HERE=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Use Python with assertions enabled')
sys.set_int_max_str_digits(0)
levels=[(33,2881672198),(440,2**436),(6800,2**6800),(8205,2**8192)]
def generate():
    out=['import LiftBound','', 'namespace Window.Warning.Lift', 'open Window.K',
         'set_option maxHeartbeats 1600000', 'set_option maxRecDepth 4096',
         'set_option exponentiation.threshold 20000','']
    ref=[]
    for b,low in levels:
        seed=roots(b)
        assert low<=min(seed)
        assert all(x%16==i and total(x)%2**b==0 for i,x in enumerate(seed))
        cap=str(low) if b==33 else '2^'+str(low.bit_length()-1)
        out.extend([
            f'def seed{b} (i : Fin (2^4)) : Nat :=',
            '  (['+',\n    '.join(map(str,seed))+'] : List Nat)[i.val]?.getD 0',
            f'theorem valid{b} : Valid 4 {b} ({cap}) seed{b} := by decide +kernel',''])
        ref.append(dict(bits=b,branch=seed.index(min(seed)),minimumBits=min(seed).bit_length(),guaranteed=cap))
        print('row',ref[-1])
    out+=['end Window.Warning.Lift','']
    return '\n'.join(out),ref
def check():
    src,ref=generate()
    target=HERE/'Table16.lean'
    if '--write' in sys.argv and not target.exists():
        with target.open('x',encoding='utf8',newline='\n')as f:f.write(src)
    assert target.read_text(encoding='utf8')==src
    assert total(2881672198)>=2**440 and total(2**436)>=2**6800 and total(2**6800)>=2**8205
    assert min(roots(33))==2881672198
    for n in range(4096):
        s=sum(math.comb(n,j) for j in range(17))
        assert total(n)==s and ev(P,n)==math.factorial(16)*s
        assert (s.bit_count()==1)==(n<=16 or n==33)
    print('PASS 64 lifted representatives, growth checks and all 4096 finite controls')
if __name__=='__main__':check()
