"""Bind the original order and physical error pair to two checked question panels."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=32,'Use 1 through 32 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0]=='pair,order' and lines[1].count(',')==1,
            'Use the header pair,order and a single labelled event, such as 76,A.')
    line='event '+lines[1].replace(',',' ')
    parse(line)
    return line

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','ask.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'two-extra-questions/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Order letters A to H refer to the price 42 catalogue. The check K has position number zero and appears last on the wire. Error pair names are descending. Replies follow line order.',
            'premise':'The source sent the original order with its check. Exactly these two positions flipped. The observer hears only a deterministic request, including silence. Follow-up answers are correct.',
            'checks':'The pair 76 carries weight two and all others carry weight one. Local minimizes the individual question count without a privacy restriction. Private implements the optimal arrival-only policy for these weights. Counts concern the entire policy, not a single observation.',
            'boundary':'This record discloses the order and error pair for inspection. It does not certify those facts in an actual transaction or model the risk of showing the reply.',
            'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
            'kit_sha256':{name:digest(ROOT/name) for name in sorted(set(base))}}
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
    parser.add_argument('table',type=Path,help='Header pair,order then the error pair and source, such as 74,A.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    with args.table.open('rb') as f:raw=f.read(33)
    request(raw)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        require(digest(args.table)==sha256(raw).hexdigest(),'Table changed during replay')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('Input',m['request'])
    print('Arrival',m['wire'],'weight',m['weight'],'possible orders',m['origins'])
    print('Local',m['local'],'response',m['shortReply'])
    print('Private',m['private'],'response',m['privateReply'])
    print(m['boundary'])

if __name__=='__main__':main()
