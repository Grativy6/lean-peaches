"""Assemble and check this edition from pinned records. Default is read-only."""
import json, re, sys
from pathlib import Path
from hashlib import sha256
from names import base,kit,get,crosswalk,need
from register import fixed
from inspect_register import evidence

def render(path,text):
    if '--seed'in sys.argv:path.parent.mkdir(parents=True,exist_ok=True)
    fixed(path,text)
def read(path):return json.loads(path.read_bytes())
def dump(value):return json.dumps(value,ensure_ascii=False,indent=2)+'\n'
def small(value):return json.dumps(value,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
def sha(p):return sha256(p.read_bytes()).hexdigest()
def card(n,record):
    b=n['b']
    if b:
        tag=f'B{b:02}'
        x=read(base/'cards'/tag/'record.json')
        m=record['module']
        need(x['receipt']['scope']==m+'/ordered-requests/v1' and x['receipt']['case']==tag,tag)
        need(x['digest']==x['receipt']['evidence']['request-answer'],tag)
        stem=kit/record['folder']
        for source,h in x['receipt']['evidence'].items():
            if source not in ('request-answer','witness'):need(sha(stem/source)==h,source)
        need(sha(stem/'common'/(m+'.terms'))==record['files'][2] and ('@@ '+n['law']+'\n') in
             (stem/'common'/(m+'.terms')).read_text(),m)
        probe=x['control']
        fact=f"{x['count']:,} rows · {x['unique']:,} distinct inputs"
        split='Two Rust builds · both orders · changed answer detected'
        rec=f'python3 -B replay.py {b}   ·   cards/{tag}/record.json'
        h=x['digest']
        control=f"""[Row receipt](record.json) · [Python reference](../../../{record['folder']}/check.py) · [Rust](../../../{record['folder']}/rust/) · [Proof map](../../../{record['folder']}/MAP.md)

**{n['law']}** · {n['link']}

{n['extra']}

On row {probe['index']}, send `{probe['request']}`. Both readers report `{probe['answer']}`. Change the captured answer to `{probe['changed']}` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory."""
    else:
        tag='names'
        log=(base/'results/joined.txt').read_text()
        h=re.search(r'(?m)^STREAM 6072 .* ([a-f0-9]{64})$',log)[1]
        need(all(f'MATCH Rust opt-level {l}' in log for l in (0,3)),tag)
        fact='6,072 rows · two dictionaries'
        split='Two Rust builds · changed stamp and dropped edge detected'
        rec='python3 -B inspect_register.py   ·   results/joined.txt'
        control=f"""[Outputs](../../results/joined.txt) · [Python](../../inspect_register.py) · [Rust](../../inspect.rs) · [Proof map](../../MAP.md)

{n['extra']}

The digest covers P (prefix), H (header), E (edge) and X (cross-reading) rows, including LF. Test a duplicate stamp on B08 and hide the edge between B06 and B50. The two tests check different failure modes. Both programs could still be handed the same wrong set of files. Use the crosswalk for provenance."""
    data=dict(run=(tag if b else 'B08 companion')+' · '+n['title'],date='27 Dec 2026',question=n['question'],scope=n['scope'],
        python=n['python'],rust=n['rust'],shared=n['shared'],status='Match',finding=fact,breakdown=split,limits=n['limits'],receipt=rec,digest=h)
    p=base/'cards'/tag
    need(re.fullmatch('[a-f0-9]{64}',h),'invalid digest')
    render(p/'CRAB-APPLES.json',dump(data))
    template=(kit/'crab-apples/Crab-Apples.html').read_text(encoding='utf8')
    out,k=re.subn('(<script id="saved" type="application/json">)[^<]+',lambda m:m[1]+small(data),template)
    need(k==1,'template')
    render(p/'CRAB-APPLES.html',out)
    render(p/'CRAB-APPLES.md',f"""# {data['run']}

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## {data['question']}

{data['scope']}

| Reader | Method |
| --- | --- |
| Python | {data['python']} |
| Rust | {data['rust']} |

**Shared ground** · {data['shared']}

**Match** · {fact}. {split}.

{control}

**Limit** · {data['limits']}

`{rec}`

SHA-256 `{h}`
""")
    return data

def prepare():
    rows=crosswalk()
    notes=read(base/'notes.json')
    need([x['b']for x in notes]==[2,3,4,5,6,7,8,0],'notes')
    for n in notes:card(n,rows[n['b']-1]if n['b']else None)
    data=read(base/'plan.json')
    names=get()
    stream=('\n'.join(evidence(names,data))+'\n').encode('ascii')
    need(sha256(stream).hexdigest()==read(base/'cards/names/CRAB-APPLES.json')['digest'],'stream binding')
    xrows=[]
    for line in stream.decode().splitlines():
        if line.startswith('X '):
            _,key,slot,a,b=line.split()
            xrows.append([key,int(slot),int(a),int(b)])
    xrows.sort(key=lambda v:(max(v[2],v[3]),v))
    need([r for r in xrows if all(r[2:])and r[2]!=r[3]][0]==['EdgeLaw',3,8,25],'first encounter')
    out=dict(rows=[[r['module'],r['title'],r['folder'],r['public_id']] for r in rows],
             early=data['early'],later=data['later'],floors=data['floors'],x=xrows,
             trail=[{**n,'count':read(base/'cards'/('B%02d'%n['b'])/'record.json')['count']}for n in notes if n['b']])
    page=(base/'desk.html.in').read_text(encoding='utf8')
    need(page.count('@@INDEX@@')==1,'desk placeholder')
    render(base/'index.html',page.replace('@@INDEX@@',small(out)))
    print('PASS 7 study cards, one extra B08 comparison and all',len(xrows),'readings')
if __name__=='__main__':prepare()
