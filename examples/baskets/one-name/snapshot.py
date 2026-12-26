"""Reconcile the seven earlier packages. Run from an extracted collection or give its path."""
from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import json,sys,re

ROOT=Path(__file__).resolve().parent
SAMPLE=ROOT/'common/census'
ORDER={'run-names':'RunNames','revisions':'LaterOffer','one-bit-printer':'Printer',
       'third-use':'Quota','one-lamp':'Lamp','new-marks':'Palette','last-spent':'LastSpent'}


def require(ok,why):
    if not ok:raise ValueError(why)


def exports(root):
    modules={}
    seen=defaultdict(list)
    ids=defaultdict(list)
    for kit,own in ORDER.items():
        base=root/kit
        log=(base/'results/Verification.txt').read_text()
        require('PASS rocqchk' in log and 'PASS leanchecker and lean4lean' in log,kit)
        for common in sorted((base/'common').glob('*.terms')):
            module=common.stem
            require(module in ORDER.values(),module)
            prefix='' if own==module else 'pinned/'
            sha=lambda p:sha256(p.read_bytes()).hexdigest()
            lean=base/'lean'/(prefix+module+'.lean')
            rocq=base/'rocq'/(prefix+module+'.v')
            row={'lean':sha(lean),'rocq':sha(rocq),'common':sha(common)}
            for p in [lean,rocq]:
                require(('Source '+p.name+' '+sha(p)) in log,'source mismatch '+str(p))
            require(row['common'] in log,'contract mismatch '+str(common))
            require(row==modules.setdefault(module,row),('different inputs',kit,module))
            seen[module].append(kit)
            names=re.findall(r'(?m)^@@ (\w+Law)$',common.read_text(encoding='utf8'))
            require(len(names)==len(set(names))>0,'bad law headers')
            for name in names:
                ids[module,name].append(kit)
    require(set(ORDER.values())==set(seen),'omitted module')
    keys=sorted({k for m,k in ids})
    moves=[]
    for mid,(kit,module) in enumerate(ORDER.items()):
        require(kit in seen[module],('missing authoring kit',kit))
        names=sorted(keys.index(k) for m,k in ids if m==module)
        moves.append({'number':mid,'module':module,'kit':kit,'files':modules[module],
                      'appearances':seen[module],'names':names})
    return {'version':'First seven / 25 Dec 2026','names':keys,'modules':moves}


def summarize(data):
    print('Bundles',len(data['modules']),'appearances',
          sum(len(m['appearances'])*len(m['names']) for m in data['modules']),
          'qualified',sum(len(m['names']) for m in data['modules']),'local names',len(data['names']))
    for i,name in enumerate(data['names']):
        who=[m['module'] for m in data['modules'] if i in m['names']]
        if len(who)>1:print(i,name,' '.join(who))


if __name__=='__main__':
    d=exports(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT.parent)
    frozen=json.loads((SAMPLE/'index.json').read_bytes())
    require(frozen==d,'Census changed')
    summarize(d)
    print('PASS source inventories and recorded hashes match the seven-kit snapshot.')
