"""Fresh invoice enumerations. Compare explicit histories to the original arithmetic readers."""
from math import isqrt
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from lostmail import need,show

def histories(n):
    # A bit at rank k buys k extra units. Text reads from largest to smallest rate.
    table=defaultdict(list)
    for word in product('01',repeat=n):
        charge=sum(i*(1+int(c))for i,c in enumerate(reversed(word),1))
        table[charge].append(''.join(word))
    return table

def fees():
    # Test square indices directly for triangularity. No recurrence.
    roots=[]
    for c in range(2,210):
        d=(isqrt(1+8*c*c)-1)//2
        if d*(d+1)==2*c*c:roots.append((c,d))
    need(roots[:3]==[(6,8),(35,49),(204,288)],'insufficient brackets')
    ledger=[]
    for cap in range(4097):
        groups=[(c,d,cap//(2*c*c))for c,d in reversed(roots)if 2*c*c<=cap]
        c0,d0=next((c,d)for c,d in roots if 2*c*c>cap)
        keys=[(n*2*c*c,n*(2*c*c-2),n,2*n)for c,d,size in groups for n in range(size,0,-1)]
        base=sum(r[2]for r in keys)
        tail=';'.join(map(show,groups))or'-'
        ledger.append((f'invoice {cap}',f'invoice {len(keys)} {base} {2*base} {base.bit_length()} {c0} {d0} {tail}'))
        if cap in (0,71,72,144,288,511,512,576,721,2449,2450,2451,4096):
            for i,row in enumerate(keys,1):
                answer=f'row {i} '+' '.join(map(str,row))
                ledger.extend([(f'row {cap} {i}',answer),(f'find {cap} {row[0]} {row[1]}',answer)])
            ledger.append((f'row {cap} {len(keys)+1}','no-row'))
            if len(keys)<=10:
                words=histories(len(keys))
                for fee,ids in sorted(words.items()):
                    for s in ids:ledger.append((f"charge {cap} {s or '-'}",f'total {fee}'))
                for t in range(base*2+2):
                    ledger.append((f'ways {cap} {t}',f'ways {len(words.get(t,[]))}'))
    probe=ledger.index(('ways 512 42','ways 8'))
    bad=[('invoice 02','syntax'),('invoice -1','syntax'),('charge 512 x','wrong-replies'),
         ('invoice 18446744073709551616','outside'),('','syntax')]
    return ledger+bad,len(bad),dict(through=4096,roots=roots,orders=histories(7)[42]),probe
def label(group):
    if not group:return '0:-'
    return str(len(group))+':'+''.join(s[0]if len(set(s))==1 else'?'for s in zip(*group,strict=True))
def till():
    result=[]
    for k in range(2,11):
        table=histories(k)
        for t in range(min(table)-1,max(table)+2):
            words=table.get(t,[])
            ask=f'test {k} {t}'
            if not words:
                result.append((ask,'none'))
                continue
            all1=all(len(set(col))==2 for col in zip(*words,strict=True));all2=True
            for a,b in combinations(range(1,k+1),2):
                data=[[]for _ in range(4)]
                for w in words:data[int(w[-a])+2*int(w[-b])].append(w)
                all2&=all(data)
                row=f'{k} {t} {a} {b}'
                result.append(('pair '+row,' '.join(map(label,data))))
                if k<=8:
                    for i,g in enumerate(data):
                        for rank,x in enumerate(g+['no-path']):
                            result.append((f'pick {row} {i} {rank}',x))
            result.append((ask,f'fit {int(all1)} {int(all2)}'))
    probe=next(i for i,(q,_)in enumerate(result)if q=='pair 7 42 6 7')
    bad=[('test 1 1','shape'),('test 07 42','syntax'),('pair 7 42 1 1','shape'),
         ('pick 4 15 2 3 4 0','shape'),('','syntax')]
    return result+bad,len(bad),dict(through=10,picksThrough=8,cell=result[probe][1]),probe

def answer(rows,query):
    freqs=Counter(''.join(r[-int(i)]for i in query)for r in rows)
    return ''.join(str(freqs[format(x,'0'+str(len(query))+'b')])for x in range(2**len(query)))
def audit(rows):
    # Infer the two parts from pair multiplicities. Recover the extra check by testing all 128
    # completions with first bit zero on sheets in scope.
    words=sorted(rows)
    counts={''.join(q):answer(words,q)for q in combinations('1234567',2)}
    ok=all('0'not in v for v in counts.values())
    anti=all(s.translate(str.maketrans('01','10'))in words for s in words)
    edges=[q for q,n in counts.items()if n=='2222']
    faces=[''.join(q)for q in combinations('1234567',3)if answer(words,q)=='11111111']
    graph=show(edges)+' '+show(faces)
    if not(anti and ok):return f'outside {int(anti)} {int(ok)} '+graph
    codes=[int(''.join(col),2)for col in zip(*words[:4],strict=True)]
    missing=set(range(8)).difference(codes,[15-x for x in codes])
    vertices=Counter(''.join(edges))
    triple=''.join(i for i in '1234567'if vertices[i]==2)
    need(len(missing)==1 and len(triple)==3,'classification')
    pairs=[(i,j,sum(x!=y for x,y in zip(words[i],words[j],strict=True)))for i,j in combinations(range(8),2)]
    before=Counter(n for i,j,n in pairs)
    answers=['0'+format(x,'07b')for x in range(128)]
    valid=[s for s in answers if all(n+(s[i]!=s[j])in (4,8)for i,j,n in pairs)]
    need(len(valid)==1,'completion')
    bits=valid[0]
    if sum(int(words[0][-int(k)])for k in triple)%2:bits=bits.translate(str.maketrans('01','10'))
    after=Counter(n+(bits[i]!=bits[j])for i,j,n in pairs)
    return f'fits {show(codes)} {missing.pop()} {triple} {bits} {graph} {before[3]},{before[4]},{before[7]} {after[4]},{after[8]}'
def face():
    words=histories(7)[42]
    base=show(words)
    result=[];sheets=[]
    def flip(w,i):
        return w[:i]+str(1-int(w[i]))+w[i+1:]
    for x in range(128):sheets.append([format(int(w,2)^x,'07b')for w in words])
    for k,row in enumerate(words):
        for i in range(7):
            s=words.copy();s[k]=flip(row,i);sheets.append(s)
    for k in range(7):
        for j in range(k+1,7):
            perm=list(range(7));perm[k],perm[j]=j,k
            sheets.append([''.join(w[i]for i in perm)for w in words])
    for i,rows in enumerate(sheets):
        packet=show(rows)
        result.append(('audit '+packet,audit(rows)))
        for query in (permutations('1234567',3)if i in (0,1,127)else combinations('1234567',3)):
            q=''.join(query)
            result.append(('read '+packet+' '+q,answer(rows,q)))
    probe=result.index(('read '+base+' 124','11111111'))
    bad=[('audit 001','shape'),('audit '+show([words[0]]*8),'repeated'),
         ('read '+base+' 112','query'),('read '+base+' 802','query'),('','syntax')]
    return result+bad,len(bad),dict(original=result[0][1],sheets=len(sheets),
        flips=56,changes=sum(q.startswith('audit ')and r.startswith('outside ')for q,r in result)),probe
def cases(b):
    return {60:fees,61:till,62:face}[b]()
