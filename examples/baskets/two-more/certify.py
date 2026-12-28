"""Regenerate an individual double-flag receipt from your own count file."""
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
    require(len(lines)==3 and lines[0].startswith('old,') and lines[1].startswith('new,') and lines[2].startswith('target,'),
            'Use old, new and target as the three CSV row labels, with no spaces')
    values=[lines[2][7:],lines[0][4:],lines[1][4:]]
    require(all(x and all(c in '0123456789,' for c in x) for x in values),'CSV counts only')
    line='audit '+' '.join(values)
    return query(*parse(line))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','twomore.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    old,new,k=parse(line)
    report={'format':'two-more/1',**result,'target':k,'old':old,'new':new,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Bins start at zero. Use the same mass unit for both rows. The target counts cases both added reviewers flagged.',
            'premise':'Exact fixed case set and old flags, two new binary reviews. Collapse the identities behind one new flag.',
            'checks':'Overlap interval, uniqueness, per-bin ranges, maximum trade count and matching ceiling, target witness or exclusion. If incompatible, a concrete cut contradiction or total mismatch.',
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
    parser.add_argument('counts',type=Path,help='Three CSV rows labeled old, new and target')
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
        print('Compatible. Exact double-flag interval',m['low'],'to',m['high'])
        print('Unique count table?',m['low']==m['high'],'Claim',m['target'],m['status'])
        print('Baseline',m['base'],'single capacities',m['room'])
        print('Trades',m['peak'],'matched by costs',m['price'])
        if m['status']=='yes':print('Witness by old group',list(zip(m['stays'],m['singles'],m['doubles'])))
    elif m['kind']=='total':
        print('Impossible. Different masses',m['left'],m['right'])
    else:
        print('Impossible. At bin',m['i'],'the new cumulative count is',m['kind'],'its allowed range by',m['gap'])
    print(m['boundary'])

if __name__=='__main__':main()
