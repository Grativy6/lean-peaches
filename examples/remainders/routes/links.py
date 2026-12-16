"""Additional partition control on the later reader. Run in a fresh process."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys
import check,published

PIN="8390f2cef74e75e22ff64b5fe794829cca6298ad"


def verify(api):
    old=published.test(api)
    print(PIN,"single sources",old["fixed_checks"],"tests",old["minima"])
    values=[0]+[1]*6
    fixed={}
    for labels in published.partitions(6):
        source=[0]+[x+1 for x in labels]
        fixed[labels]=set(check.acceptable([check.packet(x,[g]) for x,g in zip(values,source)],set(source),1))
    masks=list(check.subsets(range(7)))
    counts=Counter()
    comparisons=0
    for coarse in fixed:
        # Each possible supplier group may be split in any way.
        permitted=[good for fine,good in fixed.items() if all(fine[i]!=fine[j] or coarse[i]==coarse[j]
                    for i in range(6) for j in range(i))]
        valid=set.intersection(*permitted)
        args=dict(sources=list(range(7)),may_share=[0]+[x+1 for x in coarse])
        result=api.solve(values,1,**args)
        picked=frozenset(x-1 for x in result["rows"])
        assert picked in valid and len(picked)==min(map(len,valid))
        counts[len(picked)]+=1
        for s in masks:
            probe=api.solve(values,1,check=[x+1 for x in s],**args)
            assert (probe["status"]=="sufficient")==(s in valid)
            comparisons+=1
    assert counts=={3:202,7:1}
    print("Possible partitions, with singleton fine groups",comparisons,"tests",dict(counts))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with TemporaryDirectory(prefix="possible-groups-") as tmp:
        for mod in ("witnesses","carry","changes","reveal","gaps","math_shelf","residues"):
            path=mod+".py"
            src=subprocess.check_output(["git","--no-optional-locks","-C",sys.argv[1],
                                         "show",PIN+":"+path],timeout=15)
            (Path(tmp)/path).write_bytes(src)
        sys.path.insert(0,tmp)
        import witnesses
        assert Path(witnesses.__file__).parent==Path(tmp)
        verify(witnesses)
