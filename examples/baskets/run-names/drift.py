"""Rebuild the exact pre-guard texts and challenge a primitive, offline."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from verify import LEAN,ROCQ,ROOT,PINS,require,digest,run
import shutil,re

def before(f):
    s=f.read_text(encoding='utf8')
    if f==LEAN:
        v=s[:s.index('def six :=')]+s[s.index('\n\ndef SideReads')+1:s.index('def RadixLaw')]+s[s.index('theorem pair_law'):s.index('/-- Pin the meaning')]+ 'end RunNames\n'
        check='675cee09cd4255f4c72e7e3c171f5e69d457cff4c2de922d2c56b1de35ad2c3d'
    else:
        v=s[:s.index('Definition six :=')]+s[s.index('\n\nDefinition SideReads')+1:s.index('Definition RadixLaw')]+s[s.index('Theorem pair_law'):s.index('Theorem radix_law')].rstrip()+'\n'
        check='3772d21467f38e80dc57fe0d6c885bbb666f879b1843d54f7aa35f1fd7614d73'
    require(sha256(v.encode()).hexdigest()==check,'pre-guard digest changed')
    return v


def change(s):
    src='Nat.pow 2 b.'
    require(s.count(src)==1,'mutation target')
    return s.replace(src,'if Nat.eqb b 6 then 32 else Nat.pow 2 b.')


if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        for name,h in PINS.items():
            src=ROOT/'lean/pinned'/(name+'.lean')
            require(digest(src)==h,'pin')
            shutil.copyfile(src,d/src.name)
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        (d/LEAN.name).write_bytes(before(LEAN).encode())
        (d/ROCQ.name).write_bytes(change(before(ROCQ)).encode())
        run(d,'lean','-j2','-o','TwoReadings.olean','TwoReadings.lean')
        run(d,'lean','-j2','-o','RunNames.olean',LEAN.name)
        run(d,'rocq','c','-q',ROCQ.name)
        (d/'Observe.lean').write_text('import RunNames\nexample : RunNames.power 6 = 64 := rfl\n')
        (d/'Observe.v').write_text('Require Import RunNames.\nExample observe : power 6 = 32. Proof. reflexivity. Qed.\n')
        run(d,'lean','-j2','Observe.lean')
        run(d,'rocq','c','-q','Observe.v')
        print('BEFORE Both earlier files compile. Verified six bits is 64 on the unchanged side and 32 on the altered side.')
        (d/ROCQ.name).write_bytes(change(ROCQ.read_text(encoding='utf8')).encode())
        msg=run(d,'rocq','c','-q',ROCQ.name,error=True)
        start=ROCQ.read_text(encoding='utf8').split('Theorem radix_law')[0].count('\n')+1
        line=re.search(r'RunNames\.v", line (\d+),',msg)
        require(line and int(line[1])>=start,'wrong failure')
        print('PASS same edit rejected by new law at proof line',line[1])
