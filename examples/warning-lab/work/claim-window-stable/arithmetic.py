"""Direct finite tests of the counting, including sibling readings.
The unbounded claims are proved in Lean. Here we filter small sets by
one more digit at a time and check each entry with binomial coefficients.
"""
from math import comb

TABLE=[[1,1,1,1],[2,1,1,2],[3,6,6,17],[4,1,1,4],[5,3,4,12],[6,4,4,14],[7,9,12,167],[8,1,1,8],[9,4,6,28],[10,5,6,40],[11,16,20,2160],[12,4,4,24],[13,6,8,68],[14,12,12,60],[15,12,18,1391],[16,1,1,16],[17,5,8,64],[18,10,12,168]]
def need(x,note):
    if not x:raise ValueError(note)

def count(r,k):
    return sum(comb(r,j) for j in range(k+1))

def verify():
    checks=0
    splits=0
    for k,J,B,c in TABLE:
        m=k.bit_length()-1
        free=1<<bin(k)[2:].count("0")
        base=list(range(1<<m))
        for b in range(1,18):
            q=1<<(m+b-1)
            pairs=[(count(x,k),count(x+q,k)) for x in base]
            good=[(x,i) for x,values in zip(base,pairs) for i,v in enumerate(values)
                    if not v%(1<<b)]
            if b>1:
                mix=sum((z-w)%(1<<b)!=0 for z,w in pairs)
                locked=sum(z%(1<<b)==w%(1<<b)==0 for z,w in pairs)
                need(len(good)==2*locked+mix and mix==free,(k,b,mix))
                splits+=1
                if k==14 and b==12:
                    need((mix,locked,len(base)-mix-locked)==(2,29,93),k)
            base=sorted(x+i*q for x,i in good)
            if b>=J:need(len(base)==c,(k,b,c))
            if b+1==J:need(len(base)!=c,(k,b,c))
            if b==J:
                for t in range(J,B+1):
                    hits=[0]*(1<<(t-J))
                    for r in base:
                        for lift in range(1<<(t-J)):
                            j=count(r+(lift<<(m+J)),k)%(1<<t)
                            need(j%(1<<J)==0,(k,r,t))
                            hits[j>>J]+=1
                    need(hits==[c]*len(hits),(k,t,hits[:5]))
                    checks+=len(hits)
        print("k",k,"first",J,"stable",c,"private",(c-1).bit_length())
    print("PASS",checks,"refined readings and",splits,"splits")
    S=[1]*19
    freq=[[0]*(1<<8) for _ in range(19)]
    # Directly visit a whole period at eight bits for all readings.
    for n in range(1<<12):
        for k in range(1,19):
            if n<(1<<(k.bit_length()-1+8)):freq[k][S[k]%256]+=1
        for k in range(18,0,-1):S[k]+=S[k-1]
    for k in range(1,19):
        f=1<<bin(k)[2:].count('0')
        need(all(v>=f and not (v-f)%2 for v in freq[k]),k)
        need(all(v==f for v in freq[k][1::2]),k)
    print("PASS 4608 eight-bit cells for the parity floor and odd readings")

if __name__=="__main__":verify()
