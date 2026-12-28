"""Regenerate an individual two-clerk receipt from your own count file."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from check import query
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and len(raw)<=4096,'Provide up to 4096 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0].startswith('old,') and lines[1].startswith('new,'),
            'Two lines beginning old, and new, with no spaces')
    values=[r[4:] for r in lines]
    require(all(x and all(c in '0123456789,' for c in x) for x in values),'CSV counts only')
    line='audit '+' '.join(values)
    return query(*parse(line))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','panel.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    old,new=parse(line)
    report={'format':'picture-day/1',**result,'old':old,'new':new,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Bins start at zero. Use the same mass unit for both rows. Divide the random deletion numerators by the length of the old row.',
            'premise':'The same cases and old voices, plus one binary voice. For three voices, the range counts disagreements between the first and the added voice.',
            'checks':'A panel and its unique split, random deletion, and the disagreement interval where applicable. Otherwise a specific contradiction.',
            'boundary':'A possible pairing is not evidence of actual pairing, intent, independence or source authenticity. Program behavior is tested on individual inputs.',
            'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
            'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['review.json']=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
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
    parser.add_argument('counts',type=Path,help='Two CSV rows headed old and new')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    with args.counts.open('rb') as f:raw=f.read(4097)
    request(raw)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        require(digest(args.counts)==sha256(raw).hexdigest(),'Counts changed during replay')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('Input',m['request'])
    if m['kind']=='fits':
        print('Possible. Silent',m['silent'],'and spoke',m['voice'])
        print('Random omission numerators',m['drop'],'over',len(m['old']),'. Same as named?',m['same'])
        if 'span' in m:print('Exact disagreement interval',m['span'])
    elif m['kind']=='total':
        print('Impossible. Different masses',m['left'],m['right'])
    else:
        print('Impossible. At bin',m['i'],'the new cumulative count is',m['kind'],'its allowed range by',m['gap'])
    print(m['boundary'])

if __name__=='__main__':main()
