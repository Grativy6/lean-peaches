"""Check whether the matching rows support this first interaction among indispensable lines."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from check import ask
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and len(raw)<=262144,'Table too large')
    text=raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n')
    rows=[r.split('\t') for r in text.split('\n')]
    header,*data=rows
    require(2<=len(header)<=19 and header[:2]==['Kind','ID'],'Use Kind, ID and up to 17 rival columns')
    require(len(data)<=383 and all(len(r)==len(header) for r in data),'Use complete tab-separated rows')
    require(all(r[0] in ('Line','Match') for r in data),'Use Line or Match in the first column')
    for labels in [header,[r[1] for r in data]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    require(all(x in ('0','1') for r in data for x in r[2:]),'Use 1 and 0 for every choice')
    groups=[[],[]]
    for r in data:
        mask=sum(int(x)<<i for i,x in enumerate(r[2:]))
        groups[r[0]=='Match'].append(mask)
    result=ask(len(header)-2,*groups)
    parse(result)
    return result

def generate(line,raw,tools):
    m,d,records=parse(line)
    line=' '.join(line.split())
    if raw is not None:require(request(raw)==line,'Different input sheet')
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    meta={'format':'match-rows/1',**result,
          'visible_source':None if raw is None else {'sha256':sha256(raw).hexdigest()},
          'rivals':m,'rule_masks':d,'match_masks':records,
          'indexing':'Masks begin with the first rival at bit zero. Record numbers count only Match rows, starting at one. A zero index means no matching projection. A repeated index in a proof cell table refers to the same unordered pair.',
          'proved':'Eligible line pattern, pair-count floor, exact singleton and pair obligations, each designated projected row or its absence, every conflict flag, and whether the matching rows realize the proposed pattern within the selected union.',
          'boundary':'Only the supplied rows and names were checked. This assumes a complete, irredundant checklist when interpreting the test as a first interaction. Row identities, authorization and conversion to masks are outside the formal claim.',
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
    src.add_argument('--tsv',type=Path,help='Kind, ID and tab-separated membership flags')
    src.add_argument('--case',help='Direct row masks, e.g. "audit 3 3,5,6 3 5 6"')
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
        files,rows=generate(line,raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if raw is not None:require(digest(args.tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('STATUS',m['status'],'floor',m['floor'],'required',len(m['needed']))
    print('Missing projections',m['missing'],'incompatible records',m['conflict'])
    print(m['boundary'])

if __name__=='__main__':main()
