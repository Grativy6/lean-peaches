"""Reduce the criterion on concrete ledgers and test Rust witnesses against full wire scans."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
from verify import run, require, digest, LEAN, ROCQ, ROOT, PINS, OLD, OLDER, EXTRA
from check import native, verify_all, encoded


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import LastSpent','open RunNames Lamp Lamp.Stage Palette LastSpent'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Lamp Palette LastSpent.']
    def formal(row):
        return '['+sep.join(('fresh','once','spent')[int(x)] for x in row)+']'
    for j,((a,i),bad) in enumerate(xs.items()):
        b=a[:i]+str(int(a[i])+1)+a[i+1:]
        n=len(a)
        terms=[f'Assign {n} {formal(a)}',f'Assign {n} {formal(b)}',
               f'choose (spentSomewhere {formal(a[i+1:])}) 1 0']
        values=[encoded(a)[1],encoded(b)[1],int('2' in a[i+1:])]
        if wrong:values[0]+=1
        left='['+sep.join(terms)+']'
        right='['+sep.join(map(str,values))+']'
        if lean:out.append(f'example : {left} = {right} := rfl')
        else:out.append(f'Example case_{j} : {left} = {right}. Proof. reflexivity. Qed.')
        if wrong:break
        step=f'Robust {formal(a[:i])} '+('fresh' if a[i]=='0' else 'spent')+' '+formal(a[i+1:])
        if a[i]=='1':
            proof='second_law _ _'
        elif not bad:
            proof='(right_law _ _ fresh).mpr ⟨rfl,rfl⟩ |>.2' if lean else 'proj2 (proj2 (right_law _ _ fresh) (conj eq_refl eq_refl))'
        else:
            proof='by intro h; have c := ((right_law _ _ fresh).mp ⟨rfl,h⟩).2; cases c'
        goal=f'deny ({step})' if bad else step
        if lean:
            proof=proof.replace('_ _ fresh',formal(a[:i])+' '+formal(a[i+1:])+' fresh')
            out.append(f'example : {goal} := {proof}')
        else:
            if a[i]=='0' and bad:
                proof=f'intro h. pose proof (proj2 (proj1 (right_law {formal(a[:i])} {formal(a[i+1:])} fresh) (conj eq_refl h))) as e. discriminate'
            else:
                proof='exact ('+proof.replace('_ _ fresh',formal(a[:i])+' '+formal(a[i+1:])+' fresh')+')'
            out.append(f'Example step_{j} : {goal}. Proof. {proof}. Qed.')
    return '\n'.join(out)+'\n'


def prove(xs,lean,d):
    if lean:
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name in [*PINS,LEAN.stem]:
            p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
            if name in PINS:require(digest(p)==PINS[name],name)
            shutil.copyfile(p,d/p.name)
            run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
        cmd=['lean','-j2','-DwarningAsError=true','Grid.lean']
    else:
        require(digest(OLD)==OLDER,'Rocq inputs')
        for p in (OLD,*(ROOT/'rocq/pinned'/(k+'.v') for k in EXTRA),ROCQ):
            if p.stem in EXTRA:require(digest(p)==EXTRA[p.stem][0],p.name)
            shutil.copyfile(p,d/p.name)
            run(d,'rocq','c','-q',p.name)
        cmd=['rocq','c','-q','Grid.v']
    for wrong in [False,True]:
        p=d/cmd[-1]
        p.write_text(render(xs,lean,wrong),encoding='utf8',newline='\n')
        msg=run(d,*cmd,error=wrong)
        if wrong:require(('Grid.lean:3:' if lean else 'Grid.v", line 4,') in msg,msg[:400])
        print('REJECT wrong first label' if wrong else 'PASS exact edit queries',p.name,digest(p))

if __name__=='__main__':
    xs={}
    for k in range(1,4):xs.update(verify_all(k))
    print(len(xs),'increments. Compare assignments, suffix and robust verdict.')
    native(xs)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
