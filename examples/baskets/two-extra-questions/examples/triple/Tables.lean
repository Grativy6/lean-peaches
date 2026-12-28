import ThirtyEight
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions ThirtyEight

def putFirst (w : Bits) := atB w 7 :: w.take 7
def confirm (i : Nat) (r : Row) := r.map (fun j=>Digit (Rate i j))
def checkedEvent (i e : Nat) (p : Row) (wire : Bits) (t : Nat) (u a v b c : Row) :=
  i<8 ∧ e<28 ∧ BadPositions e=p ∧ wire.length=8 ∧
  Delivered i e=putFirst wire ∧ Extra zero e=t ∧ Origins (putFirst wire)=u ∧
  LocalCall (putFirst wire)=a ∧ confirm i a=v ∧
  AnswerDesk (putFirst wire)=b ∧ confirm i b=c ∧
  CanAsk u b ∧ Bill AnswerDesk i=FloorAt i ∧ WeightedBill AnswerDesk (Extra zero) i=38

private theorem certify (i e : Nat) (p : Row) (wire : Bits) (t : Nat) (u a v b c : Row)
    (si : decide (i<8)=true) (se : decide (e<28)=true) (pp : BadPositions e=p)
    (k : wire.length=8) (x : Delivered i e=putFirst wire)
    (l : Extra zero e=t) (m : Origins (putFirst wire)=u)
    (y : LocalCall (putFirst wire)=a) (z : confirm i a=v)
    (q : AnswerDesk (putFirst wire)=b) (r : confirm i b=c) :
    checkedEvent i e p wire t u a v b c := by
  have hi : i<8 := of_decide_eq_true si
  have he : e<28 := of_decide_eq_true se
  refine ⟨hi,he,pp,k,x,l,m,y,z,q,r,?_,achieve_law i hi⟩
  rw [← m,← q,← x]
  exact (ThirtyEight.valid_law i e hi he).2
theorem case_0 : checkedEvent 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [1, 2] [1, 0] [2, 7] [0, 0] := by
  exact certify 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [1, 2] [1, 0] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
