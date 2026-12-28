"""Check a proposed batch of checklist deletions and locate the earliest interactions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from crosscheck import trial,number,sources,prepare,replay,parse,programs
from check import ask,names
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and len(raw)<=262144,'Table too large')
    text=raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n')
    rows=[r.split('\t') for r in text.split('\n')]
    header,*data=rows
    require(2<=len(header)<=7 and header[:2]==['Rule','Remove'],'Expected Rule, Remove and 0 to 5 rival columns')
    require(len(data)<=8 and all(len(r)==len(header) for r in data),'Use up to 8 complete rows')
    for labels in [header,[r[0] for r in data]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    require(all(x in ('0','1') for r in data for x in r[1:]),'Use 1 and 0 for every choice')
    d=[sum(int(x)<<i for i,x in enumerate(r[2:])) for r in data]
    t=sum(int(r[1])<<j for j,r in enumerate(data))
    result=ask('impact',len(header)-2,d,t)
    parse(result)
    return result

def generate(line,raw,tools,choice=None):
    m,d,t=parse(line)
    line=' '.join(line.split())
    if raw is not None:require(request(raw)==line,'Different input sheet')
    result=trial(tools,line,choice)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    meta={'format':'joint-batch/1',**result,
          'visible_source':None if raw is None else {'sha256':sha256(raw).hexdigest()},
          'rivals':m,'rule_masks':d,'removed_mask':t,
          'indexing':'Rule masks begin with rival 1 at bit zero. The batch and its candidates use the first rule at bit zero. CLI orders use broad quote 1 and rivals 2 and up. In proof and example arrays the broad quote is zero. The clock gives the position of every quote.',
          'proved':'Before and after passes, singleton total, excess, and the complete inclusion-minimal list for every subbatch. Each explicit order, inverse, waiting set, failed lines and effects are checked.',
          'boundary':'The proof starts with ordered lists of masks. Input provenance, conversion and the choice of policy are outside the proof. All labeled orders are counted equally.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['review.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
    return files,rows

def compare(folder,files):
    for name,b in files.items():
        require((folder/name).read_bytes()==b,'Different request, proof or kit at '+name)

def export(folder,files):
    folder.mkdir(exist_ok=False)
    for name,b in files.items():
        with (folder/name).open('xb') as out:out.write(b)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    src=parser.add_mutually_exclusive_group(required=True)
    src.add_argument('--tsv',type=Path,help='Tab-separated list of rules, removal flags and rival names')
    src.add_argument('--case',help='Direct row masks, e.g. "impact 3 7 3 5 6"')
    parser.add_argument('--order',help='Include one full schedule. Broad quote 1, other columns 2 and up.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources to a new folder')
    dest.add_argument('--compare',type=Path,help='Check against saved sources using separately supplied inputs')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    raw=None
    if args.tsv is not None:
        with args.tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw)
    else:
        line=args.case
        parse(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,programs(d),args.order)
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if raw is not None:require(digest(args.tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print(m['response'])
    print('Minimal interacting batches',m['candidates'])
    for row in m['examples']:
        print(row['role'],names(row['order']),row['before'],'->',row['after'])
    print(m['boundary'])

if __name__=='__main__':main()
