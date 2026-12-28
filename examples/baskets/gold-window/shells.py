import sys,struct
from lattice import sectors,primitive
from measure import need,compare

def trial():
    rows=sectors(20736);jobs=[];high=0;peaks=[];printed=0;count=0
    # An additional arithmetic control. The Rust reader uses the quadratic and factorization.
    weights=[0]*len(rows)
    for d in range(1,len(rows)):
        for i in range(d,len(rows),d):weights[i]+=(0,6,-6)[d%3]
    snapshots=[]
    for l,h in [(1,100),(101,377),(378,10000),(10001,20736)]:
        out=bytearray()
        for i in range(l,h+1):
            pts=rows[i];n=len(pts)*6
            need(n==weights[i],i)
            if n>high:high=n;peaks.append([i,n])
            printed+=n;count+=bool(n)
            out.extend(struct.pack('<H',n))
            for x,y in pts:out.extend(bytes([x,y]))
        snapshots.append([h,count,printed]);jobs.append((f'S{h}\n'.encode(),bytes(out)))
    need(snapshots[2]==[10000,2299,36294],'Review 18 census')
    anatomy={str(k):rows[k]for k in [1,3,7,13,17,21,28,49,91,151,175,268,377,3025,3844,4184,4332,4356,4449,10609,20736]}
    need(list(map(primitive,rows[7]))==list(map(primitive,rows[28]))and rows[7]!=rows[28],'size changed')
    return jobs,dict(peaks=peaks,through=snapshots,fixtures=anatomy),(0,0,4)
if __name__=='__main__':
    need(sys.argv[1]=='B104','B104')
    compare('B104','shells.rs',['shells.py','lattice.py','lattice.rs'],*trial())
