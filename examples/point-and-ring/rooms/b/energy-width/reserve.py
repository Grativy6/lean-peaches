"""Save one width for a narrow energy adjustment, keeping the basis rate."""
import ceiling
import level
from joint import I,Q


if __name__=="__main__":
    base=ceiling.N
    rate=ceiling.a
    ceiling.N=base-1
    assert ceiling.a==rate
    ceiling.check()
    assert level.C*I(124)*I(level.U).sqrt()<I(level.B).sqrt()
    e0=level.family(Q("123.0433271601"))
    e1=level.family(Q("123.0433271640"))
    assert e0<Q("23763.94") and e1>Q("23763.94")
    print("three-width inside comparison",e0.show(12),e1.show(12))
    print("outside count with one new pulse",ceiling.N+34+1)
