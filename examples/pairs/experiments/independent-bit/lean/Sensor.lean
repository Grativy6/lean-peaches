import Persist
namespace Sensor
open Persist Fault
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000
set_option Elab.async false
def allPanel (p : Panel → Prop) := ∀ g,p g
def allL (p : List Nat → Prop) := ∀ g,p g
def allN (p : Nat → Prop) := ∀ i,p i
def allB (p : Bool → Prop) := ∀ r,p r
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def timesN (x y : Nat) := x*y
def plusN (x y : Nat) := x+y
def both (x y : Prop) := x ∧ y
def iffP (x y : Prop) := x ↔ y
def negP (x : Prop) := ¬x
def off:=false
def on:=true
def once : List Nat → List Nat
 | [] => []
 | i::l => if i∈l then once l else i::once l
def three : List Nat := [1,2,3]
def lastThree : List Nat := [0,4,6]
def trustedFour : List Nat := [1,2,3,4]
def empty : List Nat := []
def high : List Nat := [138]
def separateThree : List Nat := [85,86,87]
def copiedThree : List Nat := [85,85,85]
def bothEnds : List Nat := [85,138]
def donors : List Nat := [85, 86, 87, 88, 93, 94, 97, 99, 102, 104, 105, 109, 110, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 128, 130, 131, 132]
def classify (i : Nat) := if i∈donors then 0 else if i=136 then 1 else if i=138 then 2 else 3
def physical : Panel := fun i => block (classify i)
def tenReads (r : Bool) s u t e := distinguishes lamp (target r) ten (once s) (once u) t e
def fourReads s u t e := distinguishes physical full four (once s) (once u) t e
def fourth (r : Bool) : Nat × Nat := if r then (7,23) else (11,90)
def tenTest r s u t e :=
  let a := apartEnough lamp (once s) (once u) t e
  a 5 7 ∧ a 9 13 ∧ a 5 13 ∧ a (fourth r).1 (fourth r).2
def fourTest s u t e :=
  let a := apartEnough physical (once s) (once u) t e
  a 0 1 ∧ a 2 3

def SpaceLaw : Prop :=
allPanel (fun g => allN (fun x => allN (fun y => allL (fun u =>
  allN (fun a => allN (fun b => allN (fun e =>
    iffP (overlap g x y u a b e) (leN (apart g x y u) (plusN (plusN a b) e)))))))))

def TenLaw : Prop :=
allB (fun r => allL (fun s => allL (fun u => allN (fun t => allN (fun e =>
  iffP (tenReads r s u t e) (tenTest r s u t e))))))

def BlockLaw : Prop :=
allL (fun s => allL (fun u => allN (fun t => allN (fun e =>
  iffP (fourReads s u t e) (fourTest s u t e)))))

def NameLaw : Prop :=
both (tenReads off three lastThree 1 0) (negP (tenReads on three lastThree 1 0))

def AnyLaw : Prop :=
allN (fun t => allN (fun e => tenReads on trustedFour empty t e))

def CopyLaw : Prop :=
both (fourReads high separateThree 1 0) (negP (fourReads high copiedThree 1 0))

def TwentyNineLaw : Prop :=
allN (fun t => allN (fun e => iffP (fourReads high donors t e)
    (ltN (plusN (timesN 2 t) e) 29)))

def ForeverLaw : Prop :=
allN (fun t => allN (fun e => fourReads bothEnds empty t e))

theorem space_law : SpaceLaw := by
  exact Persist.space

private def included (x y i j : Nat) :=
  (List.range 7).all fun k => decide (diff (lamp k i) (lamp k j) ≤ diff (lamp k x) (lamp k y))
private def rows : List Nat := [5,7,9,11,13,15,17,19,23,90]
private def test (r : Bool) (x y : Nat) :=
  (target r x == target r y) || included x y 5 7 || included x y 9 13 ||
    included x y 5 13 || included x y (fourth r).1 (fourth r).2
private theorem narrow (r) :
    rows.all (fun x => rows.all (test r x)) = true := by
  cases r <;> decide +kernel
private theorem mem {n} (x : ten n) : n∈rows := by
  simpa [ten,rows] using x
private theorem helps (x y i j) (w : included x y i j=true)
    (s u t e) (v : apartEnough lamp s u t e i j) : apartEnough lamp s u t e x y := by
  apply Persist.lift lamp _ _ _ _ _ v
  intro k
  by_cases h : k<7
  · exact of_decide_eq_true (List.all_eq_true.mp w k (List.mem_range.mpr h))
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Nat.add_comm 7 z]
  exact Nat.le_refl _

theorem ten_law : TenLaw := by
  intro r s u t e
  unfold iffP tenReads tenTest
  rw [Persist.separate]
  constructor
  · intro h
    refine ⟨h 5 7 (by decide) (by decide) ?_, h 9 13 (by decide) (by decide) ?_,
      h 5 13 (by decide) (by decide) ?_, h _ _ ?_ ?_ ?_⟩ <;> cases r <;> decide
  · rintro ⟨a,b,c,d⟩ x y p q ne
    have m := List.all_eq_true.mp (List.all_eq_true.mp (narrow r) x (mem p)) y (mem q)
    simp only [test,Bool.or_eq_true,beq_iff_eq] at m
    rcases m with ((((eq|h)|h)|h)|h)
    · exact False.elim (ne eq)
    · exact helps _ _ _ _ h _ _ _ _ a
    · exact helps _ _ _ _ h _ _ _ _ b
    · exact helps _ _ _ _ h _ _ _ _ c
    exact helps _ _ _ _ h _ _ _ _ d

private theorem leadLow (y) (h : y=1 ∨ y=2) (i : Nat) :
    diff (physical i 0) (physical i 1) ≤ diff (physical i 0) (physical i y) := by
  unfold physical
  rcases h with rfl|rfl <;> rcases classify i with _|_|_|z <;> first | decide | exact Nat.le_refl _
private theorem leadHigh (x) (h : x=1 ∨ x=2) (i : Nat) :
    diff (physical i 2) (physical i 3) ≤ diff (physical i x) (physical i 3) := by
  unfold physical
  rcases h with rfl|rfl <;> rcases classify i with _|_|_|z <;> first | decide | exact Nat.le_refl _
private theorem move (g : Panel) (x y : Nat) (s u t e)
    (v : apartEnough g s u t e x y) : apartEnough g s u t e y x := by
  apply Persist.lift g _ _ _ _ _ v
  intro i
  cases g i x <;> cases g i y <;> decide

theorem block_law : BlockLaw := by
  intro s u t e
  unfold iffP fourReads fourTest
  rw [Persist.separate]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide) (by decide) (by decide),h 2 3 (by decide) (by decide) (by decide)⟩
  rintro ⟨a,b⟩ x y p q ne
  have l (z) (h : z=1 ∨ z=2) := Persist.lift physical (leadLow z h) _ _ _ _ a
  have g (z) (h : z=1 ∨ z=2) := Persist.lift physical (leadHigh z h) _ _ _ _ b
  rcases p with rfl|rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl|rfl <;>
    first | contradiction | exact l _ (by decide) | exact g _ (by decide) |
      exact move _ _ _ _ _ _ _ (l _ (by decide)) | exact move _ _ _ _ _ _ _ (g _ (by decide))

theorem name_law : NameLaw := by
  unfold NameLaw both negP
  rw [show tenReads off three lastThree 1 0 ↔ _ from ten_law _ _ _ _ _,
    show tenReads on three lastThree 1 0 ↔ _ from ten_law _ _ _ _ _]
  unfold tenTest apartEnough
  decide +kernel

theorem any_law : AnyLaw := by
  intro t e
  apply (ten_law _ _ _ _ _).mpr
  exact ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide)⟩

theorem copy_law : CopyLaw := by
  constructor
  · apply (block_law _ _ _ _).mpr
    unfold fourTest apartEnough
    decide +kernel
  intro h
  have a := ((block_law _ _ _ _).mp h).1
  change 0<0 ∨ 2<1 at a
  omega

theorem twenty_nine_law : TwentyNineLaw := by
  intro t e
  constructor
  · intro h
    have a := ((block_law _ _ _ _).mp h).1
    change 0<0 ∨ 2*t+e < 29 at a
    exact a.resolve_left (by decide)
  · intro h
    exact (block_law _ _ _ _).mpr ⟨Or.inr (show 2*t+e < 29 from h),Or.inl (by decide)⟩

theorem forever_law : ForeverLaw := by
  intro t e
  exact (block_law _ _ _ _).mpr ⟨Or.inl (by decide),Or.inl (by decide)⟩
end Sensor
