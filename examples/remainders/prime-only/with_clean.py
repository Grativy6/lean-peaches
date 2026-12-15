"""Test the two changes with CLEAN PEACHES residues.py on PYTHONPATH."""
from residues import summarize, transform, verdict
from check import prime_view


WAVE = (0,1,2,1)


def wave(x):
    return WAVE[x%4]


def double_three(x):
    return 2*(x%3)


def answer(record,m):
    report=verdict(record,m)
    return report.get("remainder",report["status"])


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for a,b in (([0,4],[0,2,4]),([54,62],[54,62,68])):
        assert prime_view(a)==prime_view(b)
        old=[summarize(xs) for xs in (a,b)]
        new=[transform(record,cycle=WAVE) for record in old]
        assert new==[summarize([wave(x) for x in xs]) for xs in (a,b)]
        results=[answer(record,3) for record in new]
        assert results==[wave(a[0]),"open"]
        print(a,b,"same old prime verdicts, full records",old,"wave at 3",results)
    a,b=[0,2],[0,2,4]
    assert summarize(a)==summarize(b)==(0,2)
    actual=[[double_three(x) for x in xs] for xs in (a,b)]
    assert prime_view(actual[0])==prime_view(actual[1])
    final=[answer(summarize(xs),4) for xs in actual]
    assert final==[0,"open"]
    print(a,b,"same full record, transformed lists",actual,"at 4",final)
    # The identity affine rule changes no result.
    for xs in (a,b):
        assert transform(summarize(xs),affine=[1,0])==summarize(xs)
    for xs in ([5,6],[5,6,7]):
        print(xs,"old record",summarize(xs),"new labels",["012310"[x%6] for x in xs])


if __name__=="__main__":
    main()
