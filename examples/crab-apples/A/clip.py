"""Reproduce the local 96-bit window directly, without persisting a huge square root."""
import json,sys,ctypes
from pathlib import Path
home=Path(__file__).resolve().parent
study=home.parents[2]/'examples/warning-lab/work/claim-window-even-roots'
sys.path.insert(0,str(study))
from streams import lib, root_word
from math import factorial

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions.')
    record,=[x for x in json.loads((study/'words.json').read_bytes())if (x['k'],x['parity'])==(20,0)]
    block,=record['excerpts']
    length=len(block['bits'])
    end=record['fraction']-block['offset']
    start=end-length
    assert (end,start,length)==(187695835,187695739,96)
    # Truncating floor(sqrt(A)*2^D) by 2^(D-end) leaves the floor at end.
    print('Scale',factorial(20)<<60,'through digit',end,flush=True)
    word,digest=root_word(lib(),10,0,end)
    got=format(word%2**length,'096b')
    print('Prefix digest',digest,'length',word.bit_length(),flush=True)
    assert got==block['bits'] and got[31:65]=='0'+'1'*32+'0'
    print('PASS proposed 96-bit excerpt equals the low digits of the new integer root.',got)
