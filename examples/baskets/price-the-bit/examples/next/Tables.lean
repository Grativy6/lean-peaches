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
theorem case_0 : ticket 2450 2448 2 35 49 2 1 true true := by
  exact certify 2450 2448 2 35 49 2 1 true true rfl rfl rfl rfl rfl rfl
