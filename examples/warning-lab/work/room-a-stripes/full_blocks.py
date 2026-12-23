"""Rebuild the proposals for the five additional full blocks.
The previously checked block at 6063 is already in BundleRows8.
"""
from pathlib import Path
import sys
from compress import find, sample

HERE=Path(__file__).resolve().parent
STARTS=(12207,12335,34863,178095,223279)


def tree(k):
    data=find(k)
    def cell(a,d):
        if (a,d) not in data:
            return '(.fork '+cell(a,d+1)+' '+cell(a+(1<<d),d+1)+')'
        c,v,code,H,x=data[a,d]
        if code and H==d:
            code=1+((sample(k,a,c)[0]>>v)&1)
        return f'(.leaf {c} {v} {code} {H} {x})'
    return cell(0,0)


def render(start):
    members=',\n  '.join(tree(k) for k in range(start,start+44))
    return f'''import BlockProof

/- Proposed by full_blocks.py. Each row is one complete cover. -/
namespace Stripes.Longest
open Stripes.Tree
set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

def trees{start} : List Cover := [
  {members}]

theorem block{start} : Slide.fullBlock {start} :=
  all_positions (xs:=trees{start}) (by decide +kernel) (by decide +kernel)

end Stripes.Longest
'''


if __name__=='__main__':
    if sys.argv[1:] not in ([],['--emit']):
        raise ValueError('usage')
    files={HERE/f'BlockAt{k}.lean':render(k) for k in STARTS}
    if sys.argv[1:]:
        if any(f.exists() for f in files):
            raise FileExistsError('source already exists')
        for f,body in files.items():
            with f.open('x',encoding='utf-8',newline='\n') as out:
                out.write(body)
    for f,body in files.items():
        if f.read_text()!=body:
            raise ArithmeticError(f)
    print('5 blocks of 44 complete covers match.')
