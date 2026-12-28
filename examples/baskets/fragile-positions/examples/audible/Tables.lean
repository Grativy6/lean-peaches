import FragilePositions
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall FragilePositions

def putFirst (w : Bits) := atB w 7 :: w.take 7
def confirm (i : Nat) (r : Row) := r.map (fun j=>Digit (Rate i j))
def checkedEvent (i e : Nat) (p : Row) (wire : Bits) (t : Nat) (u a v b c : Row) :=
  i<8 ∧ e<28 ∧ BadPositions e=p ∧ wire.length=8 ∧
  Delivered i e=putFirst wire ∧ Channel (putFirst wire)=t ∧ Origins (putFirst wire)=u ∧
  LocalCall (putFirst wire)=a ∧ confirm i a=v ∧
  FromWire (putFirst wire)=b ∧ confirm i b=c ∧
  (∀ f, Honors f → EveryMix f → b.length≤CountAt f i e) ∧
  (∀ f, Honors f → a.length≤CountAt f i e)

private theorem certify (i e : Nat) (p : Row) (wire : Bits) (t : Nat) (u a v b c : Row)
    (si : decide (i<8)=true) (se : decide (e<28)=true) (pp : BadPositions e=p)
    (k : wire.length=8) (x : Delivered i e=putFirst wire)
    (l : Channel (putFirst wire)=t) (m : Origins (putFirst wire)=u)
    (y : LocalCall (putFirst wire)=a) (z : confirm i a=v)
    (q : FromWire (putFirst wire)=b) (r : confirm i b=c) :
    checkedEvent i e p wire t u a v b c := by
  have hi : i<8 := of_decide_eq_true si
  have he : e<28 := of_decide_eq_true se
  refine ⟨hi,he,pp,k,x,l,m,y,z,q,r,?_,?_⟩
  · intro f h g
    have bl : b.length=Tariff e := by
      rw [← q,← x]
      exact achieved_law _ _ hi he
    rw [bl]
    exact pointwise_law _ _ _ h g hi he
  · intro f h
    rw [← y,← x]
    exact local_floor_law _ _ _ h hi he
theorem case_0 : checkedEvent 1 0 [7, 6] [true, false, false, true, true, false, true, false] 1 [1, 4, 5] [1, 2] [1, 0] [1, 2, 4] [1, 0, 1] := by
  exact certify 1 0 [7, 6] [true, false, false, true, true, false, true, false] 1 [1, 4, 5] [1, 2] [1, 0] [1, 2, 4] [1, 0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
