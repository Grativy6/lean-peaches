"""Independent four-link control for the coordinator's withdrawal table.
Compare the actual answers on admissible deletion sets, then derive the
same classes by recording which exact return channels fit in each kept set.
"""
from itertools import combinations


def four():
    n=4
    intervals=[((1<<b)-1)^((1<<a)-1) for a,b in combinations(range(n+1),2)]
    logs=range(1,1<<len(intervals))
    # A mask of the recorded turns whose whole forward chain survives.
    keepers=[sum(1<<j for j,m in enumerate(intervals) if not (d&m))
             for d in range(1<<n)]
    count=0
    for k in range(len(intervals)+1):
        # All possible weak turn withdrawals. Zero means no return survives.
        revoked=[x for x in range(1<<len(intervals)) if x.bit_count()<=k]
        truth=[sum(1<<i for i,w in enumerate(revoked) if x&~w)
               for x in range(1<<len(intervals))]
        # Optionally return a single overflow symbol for > k live channels.
        def stamp(mask):
            return mask if mask.bit_count()<=k else -1
        assert len({(truth[x],stamp(x)) for x in range(len(truth))})==len(set(truth))
        assert len(set(truth))==len(set(map(stamp,range(len(truth)))))
        lookup={}
        costs=[]
        for h in range(n+1):
            cols=[v for d,v in enumerate(keepers) if d.bit_count()<=h]
            records={tuple(stamp(f&v) for v in cols) for f in logs}
            costs.append(len(records))
        for f in logs:
            visible=f
            for j,m in enumerate(intervals):
                if (f>>j)&1:
                    smaller=sum((f>>i)&1 for i,v in enumerate(intervals) if v!=m and v&m==v)
                    if smaller>k:
                        visible^=1<<j
            actual=tuple(truth[f&v] for v in keepers)
            assert lookup.setdefault(visible,actual)==actual
            count+=1
        assert len(set(lookup.values()))==len(lookup)==costs[-1]
        print("turn limit",k,"classes by pressure limit 0..4",*costs)
    print("validated",count,"turn-budget and initial-log pairs")


if __name__=="__main__":
    four()
