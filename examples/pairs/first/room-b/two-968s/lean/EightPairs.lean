import ReturnBit
open Window.Spill
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace EightPairs

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allMask (f : (Nat → Bool) → Prop) := ∀ s, f s
def plusN (a b : Nat) := a+b
def publicCount := Window.Spill.seen
def flag := Window.Spill.question
def someRead (p : (Nat → Bool → Nat → Nat) → Prop) := ∃ read, p read

def Menu : Nat → Prop :=
fun k => either (eqN k 14) (either (eqN k 29) (either (eqN k 46)
  (either (eqN k 27) (either (eqN k 91) (eqN k 123)))))

def Reader : Nat → (Nat → Bool) → Prop :=
fun k f => someRead (fun g => allN (fun b => allN (fun j =>
  eqN (g (publicCount k b) (f b) j) (publicCount k (plusN b j)))))

def Works : (Nat → Bool) → Prop :=
fun f => allN (fun k => implies (Menu k) (Reader k f))

def Apart : (Nat → Bool) → Nat → Nat → Prop :=
fun f i j => negP (eqB (f i) (f j))

def Conditions : (Nat → Bool) → Prop :=
fun f => both (Apart f 6 7) (both (Apart f 8 9) (both (Apart f 10 11)
  (both (Apart f 12 13) (both (Apart f 14 15) (both (Apart f 16 17)
  (both (Apart f 18 19) (Apart f 9 11)))))))

def Repeats : (Nat → Bool) → Nat → Prop :=
fun f d => allN (fun b => eqB (f (plusN b d)) (f b))

def EightLaw : Prop :=
allMask (fun f => iffP (Works f) (Conditions f))

def WitnessLaw : Prop :=
both (Works flag) (Repeats flag 4)

def CycleLaw : Prop :=
allMask (fun f => allN (fun d => implies (Works f) (implies (ltN 0 d)
  (implies (Repeats f d) (leN 4 d)))))

def CollisionLaw : Prop :=
both (both (eqN (publicCount 46 9) 968) (eqN (publicCount 46 11) 968))
     (both (eqN (publicCount 46 10) 1096) (eqN (publicCount 46 12) 1224))

private def edges : List (Nat × Nat) :=
  [(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(9,11)]

private theorem satisfies {f : Nat → Bool} (C : Conditions f)
    {i j : Nat} (p : (i,j) ∈ edges) : f i ≠ f j := by
  rcases C with ⟨a,b,c,d,e,g,h,r⟩
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact g
  · exact h
  · exact r

private def tidy (k : Nat) (t : Tree) : Bool :=
  (List.range (start t+1)).all fun j => (List.range j).all fun i =>
    decide (tally k i t 0 0=tally k j t 0 0 → j<start t ∧ (i,j) ∈ edges)

private theorem rebuild {k : Nat} {t : Tree} (V : Valid k t 0 0)
    (ok : tidy k t=true) {f : Nat → Bool} (C : Conditions f) : adequate k f := by
  classical
  have value (b : Nat) : seen k b = tally k (min b (start t)) t 0 0 := by
    rw [seen,table V (dvd_zero _)]
    rcases le_total b (start t) with lo | hi
    · rw [min_eq_left lo]
    · rw [min_eq_right hi,late_formula t hi,late_formula t le_rfl]
  have rule (i j : Nat) (lt : i < j) (le : j ≤ start t)
      (e : tally k i t 0 0=tally k j t 0 0) : j<start t ∧ (i,j) ∈ edges := by
    have A := List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
    have B := List.all_eq_true.mp A i (List.mem_range.mpr lt)
    exact (of_decide_eq_true B) e
  have stop (x y : Nat) (e : seen k x = seen k y) (g : f x=f y) :
      min x (start t) ≥ min y (start t) := by
    by_contra! h
    rw [value, value y] at e
    obtain ⟨lt,p⟩ := rule _ _ h (min_le_right _ _) e
    rw [min_eq_left (show x≤start t by omega),
        min_eq_left (show y≤start t by omega)] at p
    exact satisfies C p g
  let read (n : Nat) (q : Bool) := if h : ∃ i, seen k i=n ∧ f i=q then h.choose else 0
  refine ⟨fun n q j => seen k (read n q+j), ?_⟩
  intro b j
  have witness : ∃ i,seen k i=seen k b ∧ f i=f b := ⟨b,rfl,rfl⟩
  have E : seen k (read (seen k b) (f b))=seen k b ∧ f (read (seen k b) (f b))=f b := by
    simp only [read,dite_eq_left witness]
    exact witness.choose_spec
  have lo := stop _ _ E.1 E.2
  have hi := stop _ _ E.1.symm E.2.symm
  dsimp only
  rw [value,value (b+j)]
  congr 1
  omega

theorem eight_law : EightLaw := by
  intro f
  constructor
  · intro W
    obtain ⟨a,b,c,x⟩ := Window.Spill.constraints (f:=f) W
    have J : adequate 29 f := W 29 (by unfold Menu either eqN; decide)
    refine ⟨a,b,c,?_,?_,?_,?_,x⟩
    all_goals
      apply Window.Spill.adequate.must J <;>
        simp only [seen, table verified29 (dvd_zero _)] <;> decide +kernel
  · intro C k K
    rcases K with rfl|rfl|rfl|rfl|rfl|rfl
    · exact rebuild verified14 (by decide +kernel) C
    · exact rebuild verified29 (by decide +kernel) C
    · exact rebuild verified46 (by decide +kernel) C
    · exact rebuild verified27 (by decide +kernel) C
    · exact rebuild verified91 (by decide +kernel) C
    · exact rebuild verified123 (by decide +kernel) C

theorem witness_law : WitnessLaw := by
  refine ⟨Window.Spill.one_bit, ?_⟩
  intro b
  change question (b+4)=question b
  simp [question]

theorem cycle_law : CycleLaw := by
  intro f d W pos E
  change 0<d at pos
  change 4≤d
  by_contra! h
  obtain ⟨a,b,c,x⟩ := Window.Spill.constraints (f:=f) W
  change ∀ i, f (i+d)=f i at E
  interval_cases d
  · exact a (E 6).symm
  · exact x (E 9).symm
  · rw [show f 9=f 6 from E 6] at b
    rw [show f 10=f 7 from E 7, show f 11=f 8 from E 8] at c
    revert a b c
    cases f 6 <;> cases f 7 <;> cases f 8 <;> decide

theorem collision_law : CollisionLaw := by
  obtain ⟨p,q,x,y⟩ := Window.Spill.collision46
  exact ⟨⟨p,q⟩,x,y⟩

end EightPairs
