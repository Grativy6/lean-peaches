"""Compare closed outputs from both provers against all 17-stall binary ledgers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import re

from check import boards
from verify import ROOT, ROCQ, LEAN, PINS, digest, require, run


def cases():
    for ring in (True, False):
        m = 17 if ring else 16
        book = boards(17, ring)
        for (j, s), word in sorted(book.items()):
            # Index 17 on the ring repeats A. On the lane index 16 is Q.
            xs = [(word >> (i % 17)) & 1 for i in range(m+1)]
            terms = [f'Sale {s} {j} {i}' for i in range(m+1)]
            terms.append(f'After {m} {j}')
            xs.append((j+1) % m)
            for coin in (0, 1):
                terms.extend([f'First {s} {coin}', f'Second {s} {coin}'])
                xs.extend([coin, coin if s == 0 else 1-coin])
            yield f'row_{m}_{j}_{s}', terms, xs


def source(lean, wrong):
    if lean:
        lines = ['import TwoCovers', 'open TwoCovers']
    else:
        lines = ['From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import TwoCovers.']
    sep = ', ' if lean else '; '
    for name, terms, xs in cases():
        if wrong:
            xs[0] = 1-xs[0]
        sides = '['+sep.join(terms)+'] = ['+sep.join(map(str,xs))+']'
        lines.append('example : '+sides+' := rfl' if lean else
                     'Example '+name+' : '+sides+'. Proof. reflexivity. Qed.')
        if wrong:
            break
    return '\n'.join(lines)+'\n'


def challenge(d, lean):
    if lean:
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name in (*PINS, 'TwoCovers'):
            src = LEAN if name=='TwoCovers' else ROOT/'lean/pinned'/(name+'.lean')
            if name in PINS:
                require(digest(src)==PINS[name], 'pinned source changed')
            shutil.copyfile(src,d/src.name)
            run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',src.name)
        cmd=['lean','-j2','Oracle.lean']
    else:
        shutil.copyfile(ROCQ,d/ROCQ.name)
        run(d,'rocq','c','-q',ROCQ.name)
        cmd=['rocq','c','-q','Oracle.v']
    for wrong in (False,True):
        file=d/cmd[-1]
        file.write_bytes(source(lean,wrong).encode())
        msg=run(d,*cmd,error=wrong)
        if wrong:
            require(re.search(r'Oracle\.lean:3:|Oracle\.v", line 4,',msg), msg[:450])
            print('REJECT',file.name,'altered first sale')
        else:
            print('PASS',file.name, 'all rows by reflexivity',digest(file))


if __name__=='__main__':
    rows=list(cases())
    require(len(rows)==66,'expected 34 ring and 32 line ledgers')
    print('Derived from all 131,072 words per layout. Includes the repeated ring endpoint.')
    print(sum(len(xs)-5 for _,_,xs in rows),'sales and',len(rows)*5,'successor and width values per prover.')
    for which in (True,False):
        with TemporaryDirectory() as td:
            challenge(Path(td),which)
