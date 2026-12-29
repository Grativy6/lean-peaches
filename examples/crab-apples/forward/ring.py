"""Blue velocities from the conservation laws, in units of 1/d."""
def cases(i):
    assert i==34
    return [(d,) for d in range(2,129,2)]

def solve(i,case):
    d,=case
    copper_in=9*d//2
    # Eliminate Copper via momentum. Separate fixes z. The energy sphere
    # centered at (9d/4,0,0) has radius 9d/4, bounding x and |y|.
    out=[]
    for x in range(copper_in+1):
        for y in range(-(copper_in//2),copper_in//2+1):
            z=9*d-2*(x+y)
            if (copper_in-x)**2+y*y+z*z+x*x+y*y+z*z==copper_in**2:
                out.append((x,y,z,int(x==y==2*z)))
    return [len(out),*sum((list(p)for p in out),[])]

def inspect(i,data):
    rows={}
    for (d,),t in data:
        pts=[tuple(t[j:j+4])for j in range(1,len(t),4)]
        assert len(pts)==t[0] and sorted(set(pts))==pts
        assert [q[:3]for q in pts if q[3]]==[(2*d,2*d,d)]
        assert (9*d//2,0,0,0)in pts
        assert [q[:3]for q in pts if q[2]==d]==[(2*d,2*d,d)]+([(17*d//4,-d//4,d)] if d%4==0 else [])
        rows[d]=len(pts)
    assert len(rows)==64 and rows[4]>1
    top=max(rows.values())
    high=[d for d,k in rows.items()if k==top]
    return f"At quarters there are {rows[4]} candidates. The largest count is {top}, first reached at d = {high[0]}. Exactly one candidate on every grid has no sideways impulse. Depth 1 alone admits a rival on {len([d for d in rows if d%4==0])} grids."
