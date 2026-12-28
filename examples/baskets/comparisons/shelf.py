"""The edition covers the seven freshly replayed studies. The local register adds prior cards."""
from build import base,kit,need,read,render,sha,dump,crosswalk
import json,re,sys
from pathlib import Path
from hashlib import sha256
sys.path.insert(0,str(kit/'cold-reader'))
from handoff_check import compare
def checked(p):
    data=read(p/'CRAB-APPLES.json')
    page=(p/'CRAB-APPLES.html').read_text()
    embedded=json.loads(re.search(r'<script id="saved" type="application/json">([^<]+)</script>', page)[1])
    need(data==embedded and data['status']=='Match',p)
    need(re.fullmatch('[0-9a-f]{64}',data['digest']),p)
    blob=(p/'CRAB-APPLES.pdf').read_bytes()
    need(blob.startswith(b'%PDF-') and len(re.findall(rb'/Type\s*/Page\b',blob))==1,p)
    need((p/'CRAB-APPLES.md').is_file(),p)
    return data
def pins(t):
    d=kit/t['folder'];m=t['module']
    paths=[d/'lean'/(m+'.lean'),d/'rocq'/(m+'.v'),d/'common'/(m+'.terms'),d/'index.html']
    if [sha(f)for f in paths]!=t['files']:raise ValueError(d)
def run():
    meta=read(base/'notes.json')
    rows=crosswalk()
    total=0
    page=['# The first eight · comparison shelf','',
          '[Meet the two registers](index.html) · [Read the argument](README.md) · [Replay](MAP.md) · [Compare the plans](cards/names/CRAB-APPLES.md)','',
          '27 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. B01 has a separate [cold-reader study](../cold-reader/README.md). B02 through B08 each have a new scoped comparison. The register extension belongs to B08.','',
          '| Study | Try the original | Compare the readers | Scope |','|---|---|---|---|',
          '| B01 · #170 | [One test, two names](../run-names/index.html) | [Card](../cold-reader/CRAB-APPLES.html) · [Proofs](../run-names/MAP.md) | 448 scoring rows |']
    for t in rows[:8]:
        pins(t)
        i=t['b']
        if i==1:continue
        tag=f'B{i:02d}'
        d=base/'cards'/tag
        c=checked(d);r=read(d/'record.json')
        need(c['digest']==r['digest']==r['receipt']['evidence']['request-answer'],tag)
        need(r['b']==i and c['run'].startswith(tag+' · '),tag)
        total+=r['count']
        page.append(f"| {tag} · #{t['public_id']} | [{t['title']}](../{t['folder']}/index.html) | [Card](cards/{tag}/CRAB-APPLES.html) · [Details](cards/{tag}/CRAB-APPLES.md) · [Proofs](../{t['folder']}/MAP.md) | {r['count']:,} rows |")
    need(total==210137 and len(meta)==8,'coverage')
    for file,plan in [('bare',None),('book-a','early'),('book-b','later')]:
        p=read(base/'examples'/(file+'.json'))
        evidence={'rule':'exact name and mark'}
        if plan:evidence['assignment']=sha256(json.dumps(read(base/'plan.json')[plan][1:],separators=(',',':')).encode()).hexdigest()
        need(compare(dict(case='EdgeLaw',scope='B101/3',evidence=evidence),p)['status']=='equal',file)
    need(checked(base/'cards/names')['digest'] in (base/'results/joined.txt').read_text(),'register')
    page+=['','These seven new checks cover 210,137 ordered rows in each run. Each was repeated with two Rust build settings and in both orders. Repeated requests, shared implementations and malformed inputs are retained. A row count is not a count of independent tests.','',
           '## Where one study leads to another','']
    for x in meta[:-1]:page+=['- [B%02d](../%s) · %s'%(x['b'],x['story'],x['link'])]
    page+=['','These are reading directions based on the studies’ own introductions. The individual maps identify proof imports. The cross-book control combines B01’s inventory reader with B08’s name rule.','',
           '## Unresolved','','Which comparisons would still pass if both implementations were supplied the wrong register?','']
    render(base/'SHELF.md','\n'.join(page))
    print('PASS 8 basket routes, 7 new reader cards and a register companion, 3 handoff examples, 210137 rows')
if __name__=='__main__':run()
