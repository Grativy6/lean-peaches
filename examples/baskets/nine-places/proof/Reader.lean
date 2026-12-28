import NinePlaces
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions ThirtyEight NinePlaces

def putFirst (w : Bits) := atB w 7 :: w.take 7
def confirm (i : Nat) (r : Row) := r.map (fun j=>Digit (Rate i j))
def checkedEvent (f : Desk) (i e : Nat) (p : Row) (wire : Bits) (t : Nat) (u b c : Row) :=
  i<8 ∧ e<28 ∧ BadPositions e=p ∧ wire.length=8 ∧
  Delivered i e=putFirst wire ∧ Extra zero e=t ∧ Origins (putFirst wire)=u ∧
  f (putFirst wire)=b ∧ confirm i b=c ∧ CanAsk u b ∧ Capped f

private theorem certify (f : Desk) (i e : Nat) (p : Row) (wire : Bits) (t : Nat) (u b c : Row)
    (si : decide (i<8)=true) (se : decide (e<28)=true) (pp : BadPositions e=p)
    (k : wire.length=8) (x : Delivered i e=putFirst wire)
    (l : Extra zero e=t) (m : Origins (putFirst wire)=u)
    (q : f (putFirst wire)=b) (r : confirm i b=c) (h : Capped f) :
    checkedEvent f i e p wire t u b c := by
  have hi : i<8 := of_decide_eq_true si
  have he : e<28 := of_decide_eq_true se
  refine ⟨hi,he,pp,k,x,l,m,q,r,?_,h⟩
  rw [← m,← q,← x]
  exact (h.1.1 i e hi he).2

theorem cappedExample (a b : Nat) (ha : UnitSlot a) (hb : UnitSlot b) :
    Capped (Nine a b) := (attain_law a b ha hb).1.1
