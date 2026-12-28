"""Recheck the three middle y choices and their replacement prices on all four transfers to eleven."""
import paired as p
from paired import here,need
import sys,re
def main():
    files=['Tilt','Limit','Agreement','Decisions','Windows',*('Run'+str(a)+'to11' for a in range(7,11)),'Middle']
    terms=(here/'Middle.terms').read_text()
    blocks=dict(t.strip().split('\n',1)for t in terms.split('@@ ')if t.strip())
    names=blocks.pop('names').splitlines()
    need(len(names)==9 and len(blocks)==11,'status')
    for ext,head,sep,tag in [('.lean','def','\n','theorem'),('.v','Definition','.\n','Theorem')]:
        src=(here/('Middle'+ext)).read_text()
        need(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?|vm_cast_no_check)\b',src,re.I),'shortcut')
        need(re.findall(r'(?m)^'+tag+r' (\w+)',src)==names,'names')
        for k,v in blocks.items():need(src.count(head+' '+k+' :=\n  '+v+sep)==1,k)
    print('PASS middle terms',len(blocks),len(names),flush=True)
    core=p.verify_sources()
    if '--sources'in sys.argv:return
    p.study=files
    p.variants=[('Middle','threeB r10to11Fine 5','threeB r10to11Fine 4','keep_10'),
                ('Middle','threeB r10to11Fine 5','threeB r10to11Fine 6','keep_10')]
    table={**core,'Middle':names}
    if '--rocq-only'not in sys.argv:p.verify('lean',table)
    if '--lean-only'not in sys.argv:p.verify('rocq',table)
if __name__=='__main__':main()
