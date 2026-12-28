"""Short independent controls and exact replay of all short representatives."""
from pathlib import Path
from collections import Counter
import json
import sheet

BASE=Path(__file__).resolve().parent
U=16982


def fee(c,u):
    return (c*u+99)//100


def fits(c,u,v,t):
    amt=184*t*(u+3)+(184*t+1)*45+7+v+2
    assert amt==(184*u+8832)*t+v+54
    return t>=2 and amt<=fee(c,v) and amt<=5*t*max(0,fee(c,u)-3)


def interval(c,u,t):
    m=184*u+8832
    return (100*(m*t+53))//(c-100)+1, (5*(fee(c,u)-3)-m)*t-54


def screens():
    assert fee(3805,U)==646166 and 385*U//10+418*91==691845
    assert interval(3804,U,7)==(592190,675061)
    assert interval(3804,U,8)==(676788,771506)
    assert interval(3805,U,7)==(592030,681011)
    assert interval(3805,U,8)==(676605,778306)
    checks=0
    for u in [U,U+1,18000,19474,32768,65537,131072,3**35]:
        for q in (3804,3805):
            low=fee(q,u)-3
            for t in range(7,60):
                a,b=interval(q,u,t)
                for v in [low,a-1,a,a+1,b-1,b,b+1,t*5*u-1,5*t*u,5*t*u+1]:
                    assert fits(q,u,v,t)==(a<=v<=b)
                    if q==3805 and v>=low:
                        assert fits(q,u,v,v//(5*u))
                    checks+=1
    holes=[]
    for v in range(645993,771507):
        # The second row budget already excludes t>=10 over this interval.
        assert (184*U+8832)*10+v+54>fee(3804,v)
        possible=any(fits(3804,U,v,t) for t in range(2,10))
        assert possible==(v<=675061 or 676788<=v)
        if not possible:holes.append(v)
    assert holes==list(range(675062,676788)) and len(holes)==1726
    print('PASS',checks,'interval controls and',len(holes),'consecutive uncovered sizes.')


def short():
    first=next(a for a in range(13,90) if 46*(a-7)>=377+3)
    second=next(b for b in range(14,400) if 46*(b-7)>=U+3)
    assert (first,second,U)==sheet.WIDTHS and 46*(89-7)<U+3
    data=sheet.sheet()
    assert sheet.canonical(data)==(BASE/'sheet.json').read_text()
    total=Counter(c[3] for row in data for c in row['checks'])
    assert total=={'all subsets':32,'known hit':1,'between powers':99}
    payload=display(data)
    assert payload==(BASE/'words.js').read_text()
    print('PASS 132 exact subset counts. First widths',first,second,U,dict(total))
    print('PASS display matches 44 cell words and all visible prices.')
    return data


def display(data):
    keys=[]
    for a in sorted(data,key=lambda x:x['tag']):
        n=int(a['word'],16)
        keys.append([a['tag'],a['cell'],a['order'],n%65536,a['checks']])
    return 'const words = '+json.dumps(keys,separators=(',',':'))+';\n'


def sharp(rows):
    z=int(next(i['word'] for i in rows if i['cell']==37),16)
    count=0
    for d in list(range(16,130))+[377,512,1024,16982]:
        w=d-3
        x=z%(1<<w)
        y=x+(1<<w)
        assert x%8192==y%8192==37 and x%(1<<(w+1))!=y%(1<<(w+1))
        a,b=sheet.ordinary(x),sheet.ordinary(y)
        assert a%(1<<d)==b%(1<<d)==0 and (a-b)%(1<<(d+1))==1<<d
        count+=1
    print('PASS',count,'explicit pairs at cell 37. One further shared bit is impossible.')


if __name__=='__main__':
    screens()
    sharp(short())
