import OneMoreBit
open RunNames LineItems BlindTables SecondPeak OneMoreBit
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

def checkedBand (h m c p : Nat) :=
  decide (Crown m c p≤h) && decide (h<Crown m (c+1) p)
def checkRoots (h j c d : Nat) :=
  if j<h then checkedBand h (h-j) c 0 &&
    (if h=j+(h-j)/2*2 then checkedBand h ((h-j)/2) d 1 else true) else true

def ticket (h j gap c d x y : Nat) (sx ty : Bool) : Prop :=
  Brackets h j c d ∧ h-j=gap ∧
  (∀ m, Feasible h j m ↔ (sx=true ∧ m=x) ∨ (ty=true ∧ m=y)) ∧
  (Tie h j ↔ sx=true ∧ ty=true) ∧
  (Tie h j → ∀ r s v, Fits r s v h j →
      (Twin v=false ↔ timesAll r=x) ∧ (Twin v=true ↔ timesAll r=y))

private theorem check_bands (h j c d : Nat) (b : checkRoots h j c d=true) : Brackets h j c d := by
  intro ok
  change j<h at ok
  unfold checkRoots at b
  rw [ite_eq_left ok] at b
  rw [Bool.and_eq_true] at b
  obtain ⟨a,z⟩ := b
  unfold checkedBand at a
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  refine ⟨a,?_⟩
  intro e
  change h=j+(h-j)/2*2 at e
  rw [ite_eq_left e] at z
  unfold checkedBand at z
  simp only [Bool.and_eq_true,decide_eq_true_eq] at z
  exact z

private theorem certify (h j gap c d x y : Nat) (sx ty : Bool)
    (b : checkRoots h j c d=true) (g : h-j=gap)
    (a : SquareOK h j c=sx) (e : TriangleOK h j d=ty)
    (i : (if sx then gap else 0)=x) (k : (if ty then gap/2 else 0)=y) :
    ticket h j gap c d x y sx ty := by
  have z := check_bands _ _ _ _ b
  have t : Tie h j ↔ sx=true ∧ ty=true := by
    rw [← a,← e]
    exact ask_law _ _ _ _ z
  refine ⟨z,g,?_,t,?_⟩
  · intro m
    rw [show Feasible h j m ↔ Allows h j c d m from report_law _ _ _ _ m z]
    unfold Allows either both eqB eqN lit ratio two Delta minus
    rw [a,e,g,← i,← k]
    cases sx <;> cases ty <;> simp
  · intro p r s v f
    obtain ⟨sa,sb⟩ := t.mp p
    rw [sa] at i
    rw [sb] at k
    rw [← i,← k,← g]
    exact direction_law h j r s v p f
theorem case_0 : ticket 288 280 8 6 8 8 4 true true := by
  exact certify 288 280 8 6 8 8 4 true true rfl rfl rfl rfl rfl rfl
theorem case_1 : ticket 72 70 2 6 8 2 1 true true := by
  exact certify 72 70 2 6 8 2 1 true true rfl rfl rfl rfl rfl rfl
theorem case_2 : ticket 2450 2448 2 35 49 2 1 true true := by
  exact certify 2450 2448 2 35 49 2 1 true true rfl rfl rfl rfl rfl rfl
theorem case_3 : ticket 36 35 1 6 0 1 0 true false := by
  exact certify 36 35 1 6 0 1 0 true false rfl rfl rfl rfl rfl rfl
theorem case_4 : ticket 81 72 9 3 0 9 0 true false := by
  exact certify 81 72 9 3 0 9 0 true false rfl rfl rfl rfl rfl rfl
theorem case_5 : ticket 60 54 6 3 4 0 3 false true := by
  exact certify 60 54 6 3 4 0 3 false true rfl rfl rfl rfl rfl rfl
theorem case_6 : ticket 16 0 16 1 1 0 8 false true := by
  exact certify 16 0 16 1 1 0 8 false true rfl rfl rfl rfl rfl rfl
theorem case_7 : ticket 17 0 17 1 0 0 0 false false := by
  exact certify 17 0 17 1 0 0 0 false false rfl rfl rfl rfl rfl rfl
theorem case_8 : ticket 73 70 3 4 0 0 0 false false := by
  exact certify 73 70 3 4 0 0 0 false false rfl rfl rfl rfl rfl rfl
theorem case_9 : ticket 8 8 0 0 0 0 0 false false := by
  exact certify 8 8 0 0 0 0 0 false false rfl rfl rfl rfl rfl rfl
theorem case_10 : ticket 8 9 0 0 0 0 0 false false := by
  exact certify 8 9 0 0 0 0 0 false false rfl rfl rfl rfl rfl rfl
theorem case_11 : ticket 0 0 0 0 0 0 0 false false := by
  exact certify 0 0 0 0 0 0 0 false false rfl rfl rfl rfl rfl rfl
theorem case_12 : ticket 6 4 2 1 2 0 1 false true := by
  exact certify 6 4 2 1 2 0 1 false true rfl rfl rfl rfl rfl rfl
theorem case_13 : ticket 2500 2499 1 50 0 1 0 true false := by
  exact certify 2500 2499 1 50 0 1 0 true false rfl rfl rfl rfl rfl rfl
theorem case_14 : ticket 2500 2498 2 35 49 0 0 false false := by
  exact certify 2500 2498 2 35 49 0 0 false false rfl rfl rfl rfl rfl rfl
