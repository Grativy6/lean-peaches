"""Analyze one hidden comparison line using only the already visible prices or flags."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import public_request,read_report
from crosscheck import programs,trials,sources,prepare,replay
from verify import ROOT,common,digest,require

def cents(x):
    require(re.fullmatch(r'(?:0|[1-9][0-9]{0,8})(?:\.[0-9]{1,2})?',x),
            'Expected a nonnegative amount with at most 9 whole digits and 2 decimals')
    a,_,b=x.partition('.')
    return int(a)*100+int(b.ljust(2,'0'))

def grid(raw):
    require(len(raw)<=262144,'Table too large')
    text=raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n')
    rows=[r.split('\t') for r in text.split('\n')]
    headers=rows[0]
    require(1<=len(rows)<=17,'Use at most 16 complete visible item rows')
    require(3<=len(headers)<=66 and headers[:2]==['Line','Invoice'],
            'Expected Line, Invoice and 1 to 64 named quote columns separated by tabs')
    require(all(len(row)==len(headers) for row in rows),'Missing or extra cell')
    for labels in [headers,[r[0] for r in rows[1:]]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    values=[[cents(x) for x in r[1:]] for r in rows[1:]]
    masks=[''.join('0' if row[0]==row[j] else '1' for row in values) or '-'
           for j in range(1,len(headers)-1)]
    return ' '.join([str(len(values))]+masks)

def generate(line,raw,exes):
    if raw is not None:line=grid(raw)
    visible,words=public_request(line)
    request=' '.join(line.split())
    rows,reports=trials(exes,[request])
    status,high,scenarios=read_report(reports[0])
    files=sources(rows)
    before=rows[0][1].split()
    if status=='open':
        formal='A complete match and a conflict are both possible.'
        visible_check={'matching_quotes':[int(x) for x in before[1:]]}
    else:
        formal='Every completion conflicts with all supplied quotes.'
        mask=int(before[2])
        require(mask&1==0,'placeholder used as evidence')
        visible_check={'minimum_visible_size':int(before[1]),
                       'visible_indices':[j+1 for j in range(visible) if mask>>(j+1)&1]}
    base=['verify.py','check.py','crosscheck.py','certify.py','rust/invoice.rs','rust/branches.rs','rust/veil.rs']
    for folder in ['common','lean','rocq']:
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'one-line-withheld/1','visible_grid':request,'visible_lines':visible,
          'supplied_quotes':len(words),'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'visible_review':visible_check,'whole_match_possible':status=='open',
          'possible_conflict_sizes':list(range(1,high+1)),
          'formal_claim':formal+f' The possible positive minimum sizes are exactly 1 through {high}.',
          'scope':'One line is absent. Its match flag for each quote is free to vary. The other comparisons are fixed. No hidden value is required.',
          'computed_examples':[{'size':a,'hypothetical_flags':b} for a,b in scenarios],
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['range.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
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
    src.add_argument('--visible-tsv',type=Path,help='Pre-redacted UTF-8 prices. Omit the private row entirely.')
    src.add_argument('--visible',help='Visible line count and public mismatch words, e.g. "3 100 010 001"')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Write a receipt into a new folder')
    dest.add_argument('--compare',type=Path,help='Require the existing receipt to match the supplied input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.visible_tsv is not None:
        with args.visible_tsv.open('rb') as f:raw=f.read(262145)
        grid(raw)
    else:public_request(args.visible)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(args.visible,raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.visible_tsv:require(digest(args.visible_tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['range.json'])
    print(receipt['formal_claim'])
    print(receipt['scope'])
    print('On visible data',json.dumps(receipt['visible_review']))
if __name__=='__main__':main()
