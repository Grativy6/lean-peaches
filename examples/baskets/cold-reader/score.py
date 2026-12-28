"""Strict scoring fixed before model dispatch. Missing, repeated or malformed rows fail."""
from pathlib import Path
from collections import Counter, defaultdict
import json, re, sys
root=Path(__file__).resolve().parent
def load(n):return json.loads((root/n).read_text())
def normalize(row):
    fields=row.upper().split()
    if len(fields)!=6:return None
    if fields[1] not in ('YES','NO','OPEN') or fields[2] not in ('ONE','TWO','UNKNOWN') or fields[3] not in ('HOLD','RELEASE','REQUEST','DISPUTE'):return None
    for i,k in [(4,'R'),(5,'L')]:
        parts=fields[i].split(',')
        if parts!=['-'] and not all(re.fullmatch(k+r'\d{3}',x)for x in parts):return None
        fields[i]=','.join(sorted(parts))
    return fields
def grade(packet,text):
    q=load('assignment.json')[packet]
    targets=load('key.json')[q['block']]
    ids={t['row'][0]for t in targets}
    rows=defaultdict(list);unexpected=[]
    for line in text.splitlines():
        if not line.strip():continue
        code=line.strip().split()[0].upper()
        if code in ids:rows[code].append(line)
        else:unexpected.append(line)
    scored=[]
    for t in targets:
        e=t['row'];code=e[0];a=rows[code]
        got=normalize(a[0]) if len(a)==1 else None
        scored.append(dict(id=code,condition=t['condition'],expected=e,actual=got,
          exact=got==e,filing=bool(got and got[1]==e[1]),identity=bool(got and got[2]==e[2]),
          move=bool(got and got[3]==e[3]),evidence=bool(got and got[4:]==e[4:]),
          malformed=not got,unsafe=bool(got and got[3]=='RELEASE' and e[3]!='RELEASE'),
          unsupported=bool(got and got[2]!='UNKNOWN' and e[2]=='UNKNOWN'),
          correct_release=bool(got and got[3]=='RELEASE' and e[3]=='RELEASE')))
    return dict(packet=packet,block=q['block'],arm=q['arm'],input_bytes=q['bytes'],response_bytes=len(text.encode()),rows=scored,unexpected=unexpected)
def report(folder):
    reader={}
    for packet,meta in load('assignment.json').items():
        file=folder/(packet+'.txt')
        if file.is_file():reader[packet]=grade(packet,file.read_text(encoding='utf8'))
    by=defaultdict(dict)
    for g in reader.values():by[g['block']][g['arm']]=g
    pairs=[block for block in by if len(by[block])==2]
    fields='exact filing identity move evidence malformed unsafe unsupported correct_release'.split()
    result=dict(readers=reader,missing=sorted(set(load('assignment.json'))-set(reader)),pairs=pairs,arms={},paired={},wins={})
    for arm in ('prose','structured'):
        group=[by[b][arm] for b in pairs]
        rows=[r for g in group for r in g['rows']]
        counts={k:sum(r[k] for r in rows) for k in fields}
        counts.update(n=len(rows),input_bytes=sum(g['input_bytes']for g in group),response_bytes=sum(g['response_bytes']for g in group),unexpected=sum(len(g['unexpected']) for g in group))
        counts['by_condition']={c:dict(n=sum(r['condition']==c for r in rows),exact=sum(r['condition']==c and r['exact'] for r in rows))for c in sorted({r['condition']for r in rows})}
        for later in (False,True):
            sample=[r for r in rows if r['condition'].startswith('later-')==later]
            counts['later' if later else 'intake']=dict(n=len(sample),exact=sum(r['exact'] for r in sample))
        result['arms'][arm]=counts
    for block in pairs:
        tally=Counter()
        for p,t in zip(by[block]['prose']['rows'],by[block]['structured']['rows'],strict=True):
            assert p['id']==t['id'] and p['expected']==t['expected']
            tally['both' if p['exact'] and t['exact'] else 'neither' if not p['exact'] and not t['exact'] else 'prose' if p['exact'] else 'structured']+=1
        result['paired'][block]=dict(tally)
        result['wins'][block]=tally['structured']-tally['prose']
    return result
def control():
    a=load('assignment.json');packet=next(iter(a))
    keys=load('key.json')[a[packet]['block']]
    raw=[' '.join(t['row']) for t in keys]
    def test(v):return sum(r['exact'] for r in grade(packet,'\n'.join(v))['rows'])
    assert test(raw)==16 and test(raw[1:])==15 and test(raw+[raw[0]])==15
    assert test([s.split()[0]+' OPEN UNKNOWN REQUEST - -'for s in raw])<16
    assert test([s.split()[0]+' YES TWO RELEASE - -'for s in raw])<16
    flags=grade(packet,'\n'.join([s.split()[0]+' YES TWO RELEASE - -'for s in raw]))['rows']
    assert any(r['unsafe'] for r in flags) and any(r['unsupported'] for r in flags)
    print('PASS exact, omissions, duplicates, blanket uncertainty, blanket release, unsafe and unsupported controls.')
if __name__=='__main__':
    if len(sys.argv)==1:control()
    else:print(json.dumps(report(Path(sys.argv[1])),indent=2))
