"""Regenerate an ledger index receipt from your own count file."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs,query
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and len(raw)<=4096,'Provide up to 4096 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    names=['old','new','total','page']
    require(len(lines)==4 and all(s.startswith(name+',') for s,name in zip(lines,names)),
            'Use old, new, total and page as row labels')
    old,new,total,index=(r.split(',',1)[1] for r in lines)
    require(all(x and all(c in '0123456789,' for c in x) for x in [old,new,index]) and
            (total=='*' or total and total.isdigit()),'Unsigned decimal CSV counts or * for total')
    line=f'tag {total} {index} {old} {new}'
    return query(*parse(line))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','catalog.rs','previous/check.py','previous/twomore.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    old,new,k,i=parse(line)
    report={'format':'ledger-number/1',**result,'old':old,'new':new,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Bins start at zero. Use the same mass unit for both rows. Pages are zero-based. Total * uses the full catalog. A number selects ledgers with exactly that many double flags.',
            'premise':'Exact fixed case set and old flags, two new binary reviews. Collapse the identities behind one new flag.',
            'checks':'Shared room capacities, full count and minimum bits. A possible total adds its filtered count and minimum bits. A valid page has an explicit ledger. An excluded total or invalid page has a separate failure result.',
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
    parser.add_argument('counts',type=Path,help='Four CSV rows labeled old, new, total and page')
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
    print('Full catalog',m['full'],'ledgers,',m['full_width'],'bits')
    if m['status']=='empty':print('No ledger at this total. No page can be issued.')
    else:print('Selected catalog',m['count'],'ledgers,',m['width'],'bits')
    if m['status']=='outside':print('Index is outside the selected catalog.')
    if m['status']=='page':
        print('Page',m['index'],'tag',m['binary'] or '(no bits)','total',m['actual'])
        print('Neither, one, both by old group',list(zip(m['stays'],m['singles'],m['doubles'])))
    print(m['boundary'])

if __name__=='__main__':main()
