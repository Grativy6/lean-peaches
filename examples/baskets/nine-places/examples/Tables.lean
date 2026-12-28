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
theorem case_0 : checkedEvent (Nine 1 1) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 1 1) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_1 : checkedEvent (Nine 1 1) 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 1 1) 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_2 : checkedEvent (Nine 1 1) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 1 1) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_3 : checkedEvent (Nine 1 1) 1 5 [6, 4] [false, false, false, false, true, false, true, false] 1 [1] [] [] := by
  exact certify (Nine 1 1) 1 5 [6, 4] [false, false, false, false, true, false, true, false] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_4 : checkedEvent (Nine 1 1) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 1 1) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_5 : checkedEvent (Nine 1 1) 2 13 [6, 2] [false, false, true, false, false, false, true, false] 1 [2] [] [] := by
  exact certify (Nine 1 1) 2 13 [6, 2] [false, false, true, false, false, false, true, false] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_6 : checkedEvent (Nine 1 1) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 1 1) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_7 : checkedEvent (Nine 1 1) 3 25 [6, 1] [false, false, true, false, true, false, true, true] 1 [3] [] [] := by
  exact certify (Nine 1 1) 3 25 [6, 1] [false, false, true, false, true, false, true, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_8 : checkedEvent (Nine 1 1) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 1 1) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_9 : checkedEvent (Nine 1 1) 4 25 [6, 1] [true, true, false, true, false, true, false, false] 1 [4] [] [] := by
  exact certify (Nine 1 1) 4 25 [6, 1] [true, true, false, true, false, true, false, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_10 : checkedEvent (Nine 1 1) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 1 1) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_11 : checkedEvent (Nine 1 1) 5 13 [6, 2] [true, true, false, true, true, true, false, true] 1 [5] [] [] := by
  exact certify (Nine 1 1) 5 13 [6, 2] [true, true, false, true, true, true, false, true] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_12 : checkedEvent (Nine 1 1) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 1 1) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_13 : checkedEvent (Nine 1 1) 6 5 [6, 4] [true, true, true, true, false, true, false, true] 1 [6] [] [] := by
  exact certify (Nine 1 1) 6 5 [6, 4] [true, true, true, true, false, true, false, true] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_14 : checkedEvent (Nine 1 1) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 1 1) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_15 : checkedEvent (Nine 1 1) 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 1 1) 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_16 : checkedEvent (Nine 1 2) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 1 2) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_17 : checkedEvent (Nine 1 2) 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 1 2) 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_18 : checkedEvent (Nine 1 2) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 1 2) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_19 : checkedEvent (Nine 1 2) 1 6 [3, 1] [false, true, false, true, false, false, false, false] 1 [1] [] [] := by
  exact certify (Nine 1 2) 1 6 [3, 1] [false, true, false, true, false, false, false, false] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_20 : checkedEvent (Nine 1 2) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 1 2) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_21 : checkedEvent (Nine 1 2) 2 14 [5, 1] [false, true, false, false, false, true, false, false] 1 [2] [] [] := by
  exact certify (Nine 1 2) 2 14 [5, 1] [false, true, false, false, false, true, false, false] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_22 : checkedEvent (Nine 1 2) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 1 2) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_23 : checkedEvent (Nine 1 2) 3 26 [5, 2] [false, true, false, false, true, true, false, true] 1 [3] [] [] := by
  exact certify (Nine 1 2) 3 26 [5, 2] [false, true, false, false, true, true, false, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_24 : checkedEvent (Nine 1 2) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 1 2) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_25 : checkedEvent (Nine 1 2) 4 26 [5, 2] [true, false, true, true, false, false, true, false] 1 [4] [] [] := by
  exact certify (Nine 1 2) 4 26 [5, 2] [true, false, true, true, false, false, true, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_26 : checkedEvent (Nine 1 2) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 1 2) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_27 : checkedEvent (Nine 1 2) 5 14 [5, 1] [true, false, true, true, true, false, true, true] 1 [5] [] [] := by
  exact certify (Nine 1 2) 5 14 [5, 1] [true, false, true, true, true, false, true, true] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_28 : checkedEvent (Nine 1 2) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 1 2) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_29 : checkedEvent (Nine 1 2) 6 6 [3, 1] [true, false, true, false, true, true, true, true] 1 [6] [] [] := by
  exact certify (Nine 1 2) 6 6 [3, 1] [true, false, true, false, true, true, true, true] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_30 : checkedEvent (Nine 1 2) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 1 2) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_31 : checkedEvent (Nine 1 2) 7 2 [3, 2] [true, true, false, false, true, true, true, true] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 1 2) 7 2 [3, 2] [true, true, false, false, true, true, true, true] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_32 : checkedEvent (Nine 1 3) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 1 3) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_33 : checkedEvent (Nine 1 3) 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 1 3) 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_34 : checkedEvent (Nine 1 3) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 1 3) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_35 : checkedEvent (Nine 1 3) 1 7 [2, 0] [false, true, false, true, true, true, true, true] 1 [1] [] [] := by
  exact certify (Nine 1 3) 1 7 [2, 0] [false, true, false, true, true, true, true, true] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_36 : checkedEvent (Nine 1 3) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 1 3) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_37 : checkedEvent (Nine 1 3) 2 15 [4, 0] [false, true, true, true, false, true, true, true] 1 [2] [] [] := by
  exact certify (Nine 1 3) 2 15 [4, 0] [false, true, true, true, false, true, true, true] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_38 : checkedEvent (Nine 1 3) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 1 3) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_39 : checkedEvent (Nine 1 3) 3 27 [4, 3] [false, true, true, true, false, false, false, true] 1 [3] [] [] := by
  exact certify (Nine 1 3) 3 27 [4, 3] [false, true, true, true, false, false, false, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_40 : checkedEvent (Nine 1 3) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 1 3) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_41 : checkedEvent (Nine 1 3) 4 27 [4, 3] [true, false, false, false, true, true, true, false] 1 [4] [] [] := by
  exact certify (Nine 1 3) 4 27 [4, 3] [true, false, false, false, true, true, true, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_42 : checkedEvent (Nine 1 3) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 1 3) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_43 : checkedEvent (Nine 1 3) 5 15 [4, 0] [true, false, false, false, true, false, false, false] 1 [5] [] [] := by
  exact certify (Nine 1 3) 5 15 [4, 0] [true, false, false, false, true, false, false, false] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_44 : checkedEvent (Nine 1 3) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 1 3) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_45 : checkedEvent (Nine 1 3) 6 7 [2, 0] [true, false, true, false, false, false, false, false] 1 [6] [] [] := by
  exact certify (Nine 1 3) 6 7 [2, 0] [true, false, true, false, false, false, false, false] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_46 : checkedEvent (Nine 1 3) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 1 3) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_47 : checkedEvent (Nine 1 3) 7 3 [1, 0] [true, true, false, false, false, false, false, false] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 1 3) 7 3 [1, 0] [true, true, false, false, false, false, false, false] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_48 : checkedEvent (Nine 2 1) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 2 1) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_49 : checkedEvent (Nine 2 1) 0 2 [3, 2] [false, false, true, true, false, false, false, false] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 2 1) 0 2 [3, 2] [false, false, true, true, false, false, false, false] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_50 : checkedEvent (Nine 2 1) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 2 1) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_51 : checkedEvent (Nine 2 1) 1 5 [6, 4] [false, false, false, false, true, false, true, false] 1 [1] [] [] := by
  exact certify (Nine 2 1) 1 5 [6, 4] [false, false, false, false, true, false, true, false] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_52 : checkedEvent (Nine 2 1) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 2 1) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_53 : checkedEvent (Nine 2 1) 2 13 [6, 2] [false, false, true, false, false, false, true, false] 1 [2] [] [] := by
  exact certify (Nine 2 1) 2 13 [6, 2] [false, false, true, false, false, false, true, false] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_54 : checkedEvent (Nine 2 1) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 2 1) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_55 : checkedEvent (Nine 2 1) 3 25 [6, 1] [false, false, true, false, true, false, true, true] 1 [3] [] [] := by
  exact certify (Nine 2 1) 3 25 [6, 1] [false, false, true, false, true, false, true, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_56 : checkedEvent (Nine 2 1) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 2 1) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_57 : checkedEvent (Nine 2 1) 4 25 [6, 1] [true, true, false, true, false, true, false, false] 1 [4] [] [] := by
  exact certify (Nine 2 1) 4 25 [6, 1] [true, true, false, true, false, true, false, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_58 : checkedEvent (Nine 2 1) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 2 1) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_59 : checkedEvent (Nine 2 1) 5 13 [6, 2] [true, true, false, true, true, true, false, true] 1 [5] [] [] := by
  exact certify (Nine 2 1) 5 13 [6, 2] [true, true, false, true, true, true, false, true] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_60 : checkedEvent (Nine 2 1) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 2 1) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_61 : checkedEvent (Nine 2 1) 6 5 [6, 4] [true, true, true, true, false, true, false, true] 1 [6] [] [] := by
  exact certify (Nine 2 1) 6 5 [6, 4] [true, true, true, true, false, true, false, true] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_62 : checkedEvent (Nine 2 1) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 2 1) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_63 : checkedEvent (Nine 2 1) 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 2 1) 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_64 : checkedEvent (Nine 2 2) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 2 2) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_65 : checkedEvent (Nine 2 2) 0 2 [3, 2] [false, false, true, true, false, false, false, false] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 2 2) 0 2 [3, 2] [false, false, true, true, false, false, false, false] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_66 : checkedEvent (Nine 2 2) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 2 2) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_67 : checkedEvent (Nine 2 2) 1 6 [3, 1] [false, true, false, true, false, false, false, false] 1 [1] [] [] := by
  exact certify (Nine 2 2) 1 6 [3, 1] [false, true, false, true, false, false, false, false] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_68 : checkedEvent (Nine 2 2) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 2 2) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_69 : checkedEvent (Nine 2 2) 2 14 [5, 1] [false, true, false, false, false, true, false, false] 1 [2] [] [] := by
  exact certify (Nine 2 2) 2 14 [5, 1] [false, true, false, false, false, true, false, false] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_70 : checkedEvent (Nine 2 2) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 2 2) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_71 : checkedEvent (Nine 2 2) 3 26 [5, 2] [false, true, false, false, true, true, false, true] 1 [3] [] [] := by
  exact certify (Nine 2 2) 3 26 [5, 2] [false, true, false, false, true, true, false, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_72 : checkedEvent (Nine 2 2) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 2 2) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_73 : checkedEvent (Nine 2 2) 4 26 [5, 2] [true, false, true, true, false, false, true, false] 1 [4] [] [] := by
  exact certify (Nine 2 2) 4 26 [5, 2] [true, false, true, true, false, false, true, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_74 : checkedEvent (Nine 2 2) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 2 2) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_75 : checkedEvent (Nine 2 2) 5 14 [5, 1] [true, false, true, true, true, false, true, true] 1 [5] [] [] := by
  exact certify (Nine 2 2) 5 14 [5, 1] [true, false, true, true, true, false, true, true] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_76 : checkedEvent (Nine 2 2) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 2 2) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_77 : checkedEvent (Nine 2 2) 6 6 [3, 1] [true, false, true, false, true, true, true, true] 1 [6] [] [] := by
  exact certify (Nine 2 2) 6 6 [3, 1] [true, false, true, false, true, true, true, true] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_78 : checkedEvent (Nine 2 2) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 2 2) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_79 : checkedEvent (Nine 2 2) 7 2 [3, 2] [true, true, false, false, true, true, true, true] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 2 2) 7 2 [3, 2] [true, true, false, false, true, true, true, true] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_80 : checkedEvent (Nine 2 3) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 2 3) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_81 : checkedEvent (Nine 2 3) 0 2 [3, 2] [false, false, true, true, false, false, false, false] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 2 3) 0 2 [3, 2] [false, false, true, true, false, false, false, false] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_82 : checkedEvent (Nine 2 3) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 2 3) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_83 : checkedEvent (Nine 2 3) 1 7 [2, 0] [false, true, false, true, true, true, true, true] 1 [1] [] [] := by
  exact certify (Nine 2 3) 1 7 [2, 0] [false, true, false, true, true, true, true, true] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_84 : checkedEvent (Nine 2 3) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 2 3) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_85 : checkedEvent (Nine 2 3) 2 15 [4, 0] [false, true, true, true, false, true, true, true] 1 [2] [] [] := by
  exact certify (Nine 2 3) 2 15 [4, 0] [false, true, true, true, false, true, true, true] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_86 : checkedEvent (Nine 2 3) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 2 3) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_87 : checkedEvent (Nine 2 3) 3 27 [4, 3] [false, true, true, true, false, false, false, true] 1 [3] [] [] := by
  exact certify (Nine 2 3) 3 27 [4, 3] [false, true, true, true, false, false, false, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_88 : checkedEvent (Nine 2 3) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 2 3) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_89 : checkedEvent (Nine 2 3) 4 27 [4, 3] [true, false, false, false, true, true, true, false] 1 [4] [] [] := by
  exact certify (Nine 2 3) 4 27 [4, 3] [true, false, false, false, true, true, true, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_90 : checkedEvent (Nine 2 3) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 2 3) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_91 : checkedEvent (Nine 2 3) 5 15 [4, 0] [true, false, false, false, true, false, false, false] 1 [5] [] [] := by
  exact certify (Nine 2 3) 5 15 [4, 0] [true, false, false, false, true, false, false, false] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_92 : checkedEvent (Nine 2 3) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 2 3) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_93 : checkedEvent (Nine 2 3) 6 7 [2, 0] [true, false, true, false, false, false, false, false] 1 [6] [] [] := by
  exact certify (Nine 2 3) 6 7 [2, 0] [true, false, true, false, false, false, false, false] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_94 : checkedEvent (Nine 2 3) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 2 3) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_95 : checkedEvent (Nine 2 3) 7 3 [1, 0] [true, true, false, false, false, false, false, false] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 2 3) 7 3 [1, 0] [true, true, false, false, false, false, false, false] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 2 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_96 : checkedEvent (Nine 3 1) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 3 1) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_97 : checkedEvent (Nine 3 1) 0 3 [1, 0] [false, false, true, true, true, true, true, true] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 3 1) 0 3 [1, 0] [false, false, true, true, true, true, true, true] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_98 : checkedEvent (Nine 3 1) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 3 1) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_99 : checkedEvent (Nine 3 1) 1 5 [6, 4] [false, false, false, false, true, false, true, false] 1 [1] [] [] := by
  exact certify (Nine 3 1) 1 5 [6, 4] [false, false, false, false, true, false, true, false] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_100 : checkedEvent (Nine 3 1) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 3 1) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_101 : checkedEvent (Nine 3 1) 2 13 [6, 2] [false, false, true, false, false, false, true, false] 1 [2] [] [] := by
  exact certify (Nine 3 1) 2 13 [6, 2] [false, false, true, false, false, false, true, false] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_102 : checkedEvent (Nine 3 1) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 3 1) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_103 : checkedEvent (Nine 3 1) 3 25 [6, 1] [false, false, true, false, true, false, true, true] 1 [3] [] [] := by
  exact certify (Nine 3 1) 3 25 [6, 1] [false, false, true, false, true, false, true, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_104 : checkedEvent (Nine 3 1) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 3 1) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_105 : checkedEvent (Nine 3 1) 4 25 [6, 1] [true, true, false, true, false, true, false, false] 1 [4] [] [] := by
  exact certify (Nine 3 1) 4 25 [6, 1] [true, true, false, true, false, true, false, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_106 : checkedEvent (Nine 3 1) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 3 1) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_107 : checkedEvent (Nine 3 1) 5 13 [6, 2] [true, true, false, true, true, true, false, true] 1 [5] [] [] := by
  exact certify (Nine 3 1) 5 13 [6, 2] [true, true, false, true, true, true, false, true] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_108 : checkedEvent (Nine 3 1) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 3 1) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_109 : checkedEvent (Nine 3 1) 6 5 [6, 4] [true, true, true, true, false, true, false, true] 1 [6] [] [] := by
  exact certify (Nine 3 1) 6 5 [6, 4] [true, true, true, true, false, true, false, true] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_110 : checkedEvent (Nine 3 1) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 3 1) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_111 : checkedEvent (Nine 3 1) 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 3 1) 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_112 : checkedEvent (Nine 3 2) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 3 2) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_113 : checkedEvent (Nine 3 2) 0 3 [1, 0] [false, false, true, true, true, true, true, true] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 3 2) 0 3 [1, 0] [false, false, true, true, true, true, true, true] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_114 : checkedEvent (Nine 3 2) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 3 2) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_115 : checkedEvent (Nine 3 2) 1 6 [3, 1] [false, true, false, true, false, false, false, false] 1 [1] [] [] := by
  exact certify (Nine 3 2) 1 6 [3, 1] [false, true, false, true, false, false, false, false] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_116 : checkedEvent (Nine 3 2) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 3 2) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_117 : checkedEvent (Nine 3 2) 2 14 [5, 1] [false, true, false, false, false, true, false, false] 1 [2] [] [] := by
  exact certify (Nine 3 2) 2 14 [5, 1] [false, true, false, false, false, true, false, false] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_118 : checkedEvent (Nine 3 2) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 3 2) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_119 : checkedEvent (Nine 3 2) 3 26 [5, 2] [false, true, false, false, true, true, false, true] 1 [3] [] [] := by
  exact certify (Nine 3 2) 3 26 [5, 2] [false, true, false, false, true, true, false, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_120 : checkedEvent (Nine 3 2) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 3 2) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_121 : checkedEvent (Nine 3 2) 4 26 [5, 2] [true, false, true, true, false, false, true, false] 1 [4] [] [] := by
  exact certify (Nine 3 2) 4 26 [5, 2] [true, false, true, true, false, false, true, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_122 : checkedEvent (Nine 3 2) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 3 2) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_123 : checkedEvent (Nine 3 2) 5 14 [5, 1] [true, false, true, true, true, false, true, true] 1 [5] [] [] := by
  exact certify (Nine 3 2) 5 14 [5, 1] [true, false, true, true, true, false, true, true] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_124 : checkedEvent (Nine 3 2) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 3 2) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_125 : checkedEvent (Nine 3 2) 6 6 [3, 1] [true, false, true, false, true, true, true, true] 1 [6] [] [] := by
  exact certify (Nine 3 2) 6 6 [3, 1] [true, false, true, false, true, true, true, true] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_126 : checkedEvent (Nine 3 2) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 3 2) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_127 : checkedEvent (Nine 3 2) 7 2 [3, 2] [true, true, false, false, true, true, true, true] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 3 2) 7 2 [3, 2] [true, true, false, false, true, true, true, true] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 2 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_128 : checkedEvent (Nine 3 3) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] := by
  exact certify (Nine 3 3) 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_129 : checkedEvent (Nine 3 3) 0 3 [1, 0] [false, false, true, true, true, true, true, true] 1 [0] [2, 7] [1, 0] := by
  exact certify (Nine 3 3) 0 3 [1, 0] [false, false, true, true, true, true, true, true] 1 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_130 : checkedEvent (Nine 3 3) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify (Nine 3 3) 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_131 : checkedEvent (Nine 3 3) 1 7 [2, 0] [false, true, false, true, true, true, true, true] 1 [1] [] [] := by
  exact certify (Nine 3 3) 1 7 [2, 0] [false, true, false, true, true, true, true, true] 1 [1] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_132 : checkedEvent (Nine 3 3) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify (Nine 3 3) 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_133 : checkedEvent (Nine 3 3) 2 15 [4, 0] [false, true, true, true, false, true, true, true] 1 [2] [] [] := by
  exact certify (Nine 3 3) 2 15 [4, 0] [false, true, true, true, false, true, true, true] 1 [2] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_134 : checkedEvent (Nine 3 3) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify (Nine 3 3) 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_135 : checkedEvent (Nine 3 3) 3 27 [4, 3] [false, true, true, true, false, false, false, true] 1 [3] [] [] := by
  exact certify (Nine 3 3) 3 27 [4, 3] [false, true, true, true, false, false, false, true] 1 [3] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_136 : checkedEvent (Nine 3 3) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify (Nine 3 3) 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_137 : checkedEvent (Nine 3 3) 4 27 [4, 3] [true, false, false, false, true, true, true, false] 1 [4] [] [] := by
  exact certify (Nine 3 3) 4 27 [4, 3] [true, false, false, false, true, true, true, false] 1 [4] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_138 : checkedEvent (Nine 3 3) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify (Nine 3 3) 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_139 : checkedEvent (Nine 3 3) 5 15 [4, 0] [true, false, false, false, true, false, false, false] 1 [5] [] [] := by
  exact certify (Nine 3 3) 5 15 [4, 0] [true, false, false, false, true, false, false, false] 1 [5] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_140 : checkedEvent (Nine 3 3) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify (Nine 3 3) 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_141 : checkedEvent (Nine 3 3) 6 7 [2, 0] [true, false, true, false, false, false, false, false] 1 [6] [] [] := by
  exact certify (Nine 3 3) 6 7 [2, 0] [true, false, true, false, false, false, false, false] 1 [6] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_142 : checkedEvent (Nine 3 3) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] := by
  exact certify (Nine 3 3) 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_143 : checkedEvent (Nine 3 3) 7 3 [1, 0] [true, true, false, false, false, false, false, false] 1 [7] [2, 7] [0, 1] := by
  exact certify (Nine 3 3) 7 3 [1, 0] [true, true, false, false, false, false, false, false] 1 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 3 3 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_144 : checkedEvent LargeDesk 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [2, 7] [1, 0] := by
  exact certify LargeDesk 0 0 [7, 6] [true, true, true, true, true, true, false, false] 2 [0] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_145 : checkedEvent LargeDesk 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [] [] := by
  exact certify LargeDesk 0 1 [5, 4] [false, false, false, false, true, true, false, false] 1 [0] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_146 : checkedEvent LargeDesk 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] := by
  exact certify LargeDesk 1 0 [7, 6] [true, false, false, true, true, false, true, false] 2 [1, 4, 5] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_147 : checkedEvent LargeDesk 1 4 [7, 5] [true, true, true, true, true, false, true, false] 1 [1] [2, 7] [0, 0] := by
  exact certify LargeDesk 1 4 [7, 5] [true, true, true, true, true, false, true, false] 1 [1] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_148 : checkedEvent LargeDesk 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] := by
  exact certify LargeDesk 2 0 [7, 6] [true, false, true, false, false, true, true, false] 2 [2, 4, 6] [1, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_149 : checkedEvent LargeDesk 2 12 [7, 3] [true, true, true, false, true, true, true, false] 1 [2] [2, 7] [1, 0] := by
  exact certify LargeDesk 2 12 [7, 3] [true, true, true, false, true, true, true, false] 1 [2] [2, 7] [1, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_150 : checkedEvent LargeDesk 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] := by
  exact certify LargeDesk 3 0 [7, 6] [true, false, true, false, true, false, false, true] 2 [3, 5, 6] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_151 : checkedEvent LargeDesk 3 24 [7, 0] [true, true, true, false, true, false, false, false] 1 [3] [2, 7] [0, 0] := by
  exact certify LargeDesk 3 24 [7, 0] [true, true, true, false, true, false, false, false] 1 [3] [2, 7] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_152 : checkedEvent LargeDesk 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] := by
  exact certify LargeDesk 4 0 [7, 6] [false, true, false, true, false, true, true, false] 2 [1, 2, 4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_153 : checkedEvent LargeDesk 4 24 [7, 0] [false, false, false, true, false, true, true, true] 1 [4] [2, 7] [1, 1] := by
  exact certify LargeDesk 4 24 [7, 0] [false, false, false, true, false, true, true, true] 1 [4] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_154 : checkedEvent LargeDesk 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] := by
  exact certify LargeDesk 5 0 [7, 6] [false, true, false, true, true, false, false, true] 2 [1, 3, 5] [1, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_155 : checkedEvent LargeDesk 5 12 [7, 3] [false, false, false, true, false, false, false, true] 1 [5] [2, 7] [0, 1] := by
  exact certify LargeDesk 5 12 [7, 3] [false, false, false, true, false, false, false, true] 1 [5] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_156 : checkedEvent LargeDesk 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] := by
  exact certify LargeDesk 6 0 [7, 6] [false, true, true, false, false, true, false, true] 2 [2, 3, 6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_157 : checkedEvent LargeDesk 6 4 [7, 5] [false, false, false, false, false, true, false, true] 1 [6] [2, 7] [1, 1] := by
  exact certify LargeDesk 6 4 [7, 5] [false, false, false, false, false, true, false, true] 1 [6] [2, 7] [1, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_158 : checkedEvent LargeDesk 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [2, 7] [0, 1] := by
  exact certify LargeDesk 7 0 [7, 6] [false, false, false, false, false, false, true, true] 2 [7] [2, 7] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_159 : checkedEvent LargeDesk 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [] [] := by
  exact certify LargeDesk 7 1 [5, 4] [true, true, true, true, false, false, true, true] 1 [7] [] [] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
theorem case_160 : checkedEvent (Nine 1 1) 0 5 [6, 4] [false, true, true, false, true, true, false, false] 1 [0, 2, 3] [1, 2] [0, 1] := by
  exact certify (Nine 1 1) 0 5 [6, 4] [false, true, true, false, true, true, false, false] 1 [0, 2, 3] [1, 2] [0, 1] rfl rfl rfl rfl rfl rfl rfl rfl rfl (cappedExample 1 1 (by unfold UnitSlot both ltN; decide) (by unfold UnitSlot both ltN; decide))
theorem case_161 : checkedEvent LargeDesk 3 7 [2, 0] [false, true, true, false, true, true, false, false] 1 [0, 2, 3] [1, 2] [0, 0] := by
  exact certify LargeDesk 3 7 [2, 0] [false, true, true, false, true, true, false, false] 1 [0, 2, 3] [1, 2] [0, 0] rfl rfl rfl rfl rfl rfl rfl rfl rfl tenth_law.1
