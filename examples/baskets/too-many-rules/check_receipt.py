"""Replay both decisions, changed inputs, an altered receipt and the empty selection."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json
from certify import ROOT,common,request,generate,compare,export,prepare,replay,programs,require

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    raw=(ROOT/'visible.tsv').read_bytes()
    order='3,1,2,4,5,6,7'
    line=request(raw,'1',order)
    require(line=='review 3 1 1,2,3,1,2,3 '+order,'map')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=programs(d)
        prepare(d)
        b,rows=generate(line,raw,exes,'2')
        meta=json.loads(b['review.json'])
        require(meta['status']=='different ending' and (meta['required_lines'],meta['missed_lines'])==(8,4),'counts')
        left,right=meta['challenges']
        require(left['global_id']==2 and left['missed_id']==0 and right['global_id']==6 and right['missed_id']==2,'addresses')
        require(left['order_missing_only_this_rule']==[3,5,7,1,2,4,6] and
                right['order_missing_only_this_rule']==[2,3,7,1,4,5,6],'isolated challenges')
        require(right['members_in_block_order']==[5,6,4],'members')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes,'2')[0])
        reject(lambda:export(saved,b),'existing directory')
        positive=request(raw,'1','2,5,1,3,4,6,7')
        alt,y=generate(positive,raw,exes)
        v=json.loads(alt['review.json'])
        require(v['cleared_block']==1 and v['missed_lines']==0 and not v['challenges'],'cleared')
        replay(d,alt,y)
        reject(lambda:compare(saved,alt),'different order')
        reject(lambda:generate(positive,raw,exes,'0'),'no such missed line in passing case')
        reject(lambda:generate(line,raw,exes,'4'),'out of range')
        reject(lambda:generate(line,raw,exes,'01'),'leading zero')
        reject(lambda:compare(saved,generate(line,None,exes,'2')[0]),'missing source binding')
        reject(lambda:compare(saved,generate(line,raw,exes,'0')[0]),'missing selected challenge')
        blank=b'Line\tInvoice\tBroad\tOther\n'
        other,oo=generate(request(blank,'0','1,2'),blank,exes)
        require(json.loads(other['review.json'])['missed_lines']==1,'zero-item case')
        replay(d,other,oo)
        for change in ['full count','missed count','first','second','witness','member','status','order','flag']:
            m=json.loads(b['review.json'])
            if change=='full count':m['required_lines']=7
            if change=='missed count':m['missed_lines']=3
            if change=='first':m['challenges'][0]['global_id']=3
            if change=='second':m['challenges'][1]['missed_id']=3
            if change=='witness':m['challenges'][0]['order_missing_only_this_rule'].reverse()
            if change=='member':m['challenges'][0]['members_in_block_order'].reverse()
            if change=='status':m['status']='compatible'
            if change=='order':m['test_order'].reverse()
            if change=='flag':m['comparison_words'][0]='100'
            (saved/'review.json').write_bytes((json.dumps(m,indent=2,sort_keys=True)+'\n').encode())
            reject(lambda:compare(saved,b),change)
            (saved/'review.json').write_bytes(b['review.json'])
        for note,edited in [('price change, identical flags',raw.replace(b'460',b'490')),
                            ('quote renamed',raw.replace(b'Plate I',b'Steel I'))]:
            fresh,_=generate(request(edited,'1',order),edited,exes,'2')
            require(fresh['Invoice.v']==b['Invoice.v'] and fresh['Invoice.lean']==b['Invoice.lean'],'same proof')
            reject(lambda:compare(saved,fresh),note)
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for cap,w in [('1','5,5'),('1','1,2,3,4,5,6,6'),('1','1,2,3,4,5,6,8'),('00',order),('1','1 2'),('1',''),('18',order),('2',order)]:
            reject(lambda:request(raw,cap,w),'bad order or cap')
        for invalid in (raw.replace(b'460',b''),raw.replace(b'120',b'?'),raw.replace(b'Cut I',b'Plate I'),
                        raw.replace(b'460',b'450'),raw.replace(b'450\t450',b'450\t451',1)):
            reject(lambda:request(invalid,'1',order),'bad sheet or wrong shape')
        compare(saved,b)
        print('PASS both outcomes, empty test, changed inputs and altered records.')
