"""Reproduce the original surviving edit and the stronger test in a temporary directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import os,subprocess,shutil
from verify import LEAN,ROCQ,ROOT,PINS,PREVIOUS,PIN_ROCQ,digest,require,MUTATIONS,run


def earlier(lean, code):
    a,b,c,h = (
       ('def Reading', 'variable {m', '/-- A balanced total',
        '08a0b9881a0e7e2da3c889a219f752bfa0b296e93ec3eef978ca25808512a4c9')
       if lean else
       ('Definition Reading', 'Lemma bits', '(* Compare the accepted',
        '44320f2533a1e2512fd2ec88a483a979b247bfe08453092a16947cd9d5c33293'))
    before=code[:code.index(a)]+code[code.index(b):code.index(c)].rstrip()
    data=(before+('\n\nend ThreeCovers\n' if lean else '\n'))
    require(sha256(data.encode()).hexdigest()==h,'original source digest changed')
    return data


def challenge(d, lean):
    if lean:
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name,h in PINS.items():
            src=ROOT/'lean/pinned'/(name+'.lean')
            require(digest(src)==h,src)
            shutil.copyfile(src,d/src.name)
            run(d,'lean','-j2','-o',name+'.olean',src.name)
        source=LEAN
        command=['lean','-j2',source.name]
        marker='theorem match_law'
    else:
        require(digest(PREVIOUS)==PIN_ROCQ,PREVIOUS)
        shutil.copyfile(PREVIOUS,d/PREVIOUS.name)
        run(d,'rocq','c','-q',PREVIOUS.name)
        source=ROCQ
        command=['rocq','c','-q',source.name]
        marker='Theorem match_law'
    _,old,new=MUTATIONS[-1]
    code=source.read_text(encoding='utf8')
    original=earlier(lean,code)
    for text in [original,code]:
        require(text.count(old)==1,'control target')
        (d/source.name).write_bytes(text.replace(old,new).encode())
        reply=subprocess.run(command,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),
                             text=True,capture_output=True,timeout=180)
        output=reply.stdout+reply.stderr
        if text==original:
            require(reply.returncode==0,output)
            print('BEFORE',source.name,'count accepted the substitution.',output.strip())
        else:
            start=text[:text.index(marker)].count('\n')+1
            require(reply.returncode!=0 and 'error' in output.lower(),output)
            import re
            pos=re.search(r'ThreeCovers\.lean:(\d+):\d+: error' if lean else
                          r'ThreeCovers\.v", line (\d+),',output)
            require(pos and int(pos[1])>=start,output)
            print('PASS',source.name,'new MatchLaw rejected it in the proof at line',pos[1])


if __name__=='__main__':
    for language in [True,False]:
        with TemporaryDirectory() as td:
            challenge(Path(td),language)
