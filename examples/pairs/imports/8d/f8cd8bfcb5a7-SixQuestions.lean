import FirstBreak

namespace ColumnPrice
open PrimeWorkshop.Frontier

abbrev Batch := List (List ℕ)
def core := [2,5,7,41,43]
def four := [269,271,809,811]
def outer := [2,5,7,43]
def hinge := [41]
def three := [3,163,409]
def six := [3,13,19,89,163,409]
def extra := [3,19,163,409]
def paired := [7,43]

-- Use the base-p digit description on columns, including those above 410.
def crosses (i p : ℕ) := (marked 820 p).testBit i
def strikes (P : List ℕ) (i : ℕ) := P.filter (crosses i)
def rejects (P I : List ℕ) := P.filter (fun p => I.any (fun i => crosses i p))
def bill (i : ℕ) := (strikes outer i).length + 2*(strikes hinge i).length

def localRule (i : ℕ) : Bool :=
  !(four.all (fun p => !crosses i p)) ||
   ((bill i ≤ 2) && (bill i != 2 ||
    ((strikes six i).length ≤ 1 &&
      (strikes outer i).length + 2*(strikes three i).length ≤ 2 &&
      ((strikes six i).length == 0 ||
       (strikes paired i).length + (strikes extra i).length ≤ 1))))

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000 in
theorem local_table : (List.range 820).all localRule = true := by decide +kernel

theorem accounting {α : Type} (xs : List α) (f g : α → List ℕ) (a b : ℕ)
    (h : ∀ x ∈ xs, (f x).length + a*(g x).length ≤ b) :
    (xs.flatMap f).length + a*(xs.flatMap g).length ≤ b*xs.length ∧
    (b*xs.length ≤ (xs.flatMap f).length + a*(xs.flatMap g).length →
     ∀ x ∈ xs, b ≤ (f x).length + a*(g x).length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨bound,eq⟩ := ih (fun t u => h t (by simp [u]))
    have X := h x (by simp)
    simp only [List.flatMap_cons,List.length_cons,List.length_append,
      Nat.mul_add,Nat.mul_one,List.forall_mem_cons]
    constructor
    · omega
    · intro total
      exact ⟨by omega,eq (by omega)⟩

theorem cover {α : Type} (xs : List α) (f : α → List ℕ) (P : List ℕ) (d : P.Nodup)
    (h : ∀ p ∈ P, ∃ x ∈ xs, p ∈ f x) : P.length ≤ (xs.flatMap f).length :=
  d.length_le_of_subset (fun p m => List.mem_flatMap.mpr (h p m))

def lesson (I : List ℕ) :=
  valid 820 3 I ∧ value 820 I ≠ 1 ∧ ∀ p ∈ core, ¬ p ∣ value 820 I

def showsAll (W : Batch) :=
  ∀ p : ℕ, p.Prime → ((∀ I ∈ W, p ∣ value 820 I) ↔ p ∈ four)

def uses (W : Batch) (S : List ℕ) := ∀ i, i ∈ S ↔ ∃ I ∈ W, i ∈ I
def teaches (W : Batch) (S : List ℕ) :=
  (∀ I ∈ W, lesson I) ∧ showsAll W ∧ uses W S

def feasible (e u : ℕ) :=
  ∃ (W : Batch) (S : List ℕ), W.length ≤ e ∧ S.length ≤ u ∧ teaches W S

theorem exc {I : List ℕ} {p : ℕ} (pr : p.Prime) (h : ¬p ∣ value 820 I) :
    ∃ i ∈ I, crosses i p=true := by
  rw [common] at h
  push Not at h
  obtain ⟨i,m,n⟩ := h
  exact ⟨i,m,(marked_iff le_rfl pr i).mpr n⟩

theorem assemble {P I : List ℕ} (d : P.Nodup) :
    (rejects P I).length ≤ (I.flatMap (strikes P)).length := by
  apply cover _ _ _ (d.filter _)
  intro p m
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  obtain ⟨i,h,e⟩ := List.any_eq_true.mp b
  exact ⟨i,h,List.mem_filter.mpr ⟨a,e⟩⟩

theorem active {W : Batch} {S : List ℕ} (z : teaches W S) {i : ℕ} (hi : i ∈ S) :
    bill i ≤ 2 ∧ (bill i = 2 → (strikes six i).length ≤ 1 ∧
      (strikes outer i).length + 2*(strikes three i).length ≤ 2 ∧
      ((strikes six i).length=0 ∨ (strikes paired i).length + (strikes extra i).length ≤ 1)) := by
  obtain ⟨I,h,m⟩ := (z.2.2 i).mp hi
  have all : four.all (fun p => !crosses i p) = true := by
    apply List.all_eq_true.mpr
    intro p a
    have pr : p.Prime := (by decide +kernel : ∀ q ∈ four, Nat.Prime q) _ a
    have d := (common ..).mp ((z.2.1 _ pr).mpr a I h) i m
    have e : crosses i p ≠ true := fun t => (marked_iff le_rfl pr i).mp t d
    simpa using e
  have k := (z.1 I h).1.2 i m
  have rule := List.all_eq_true.mp local_table i (List.mem_range.mpr k.2)
  simp only [localRule,all,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at rule
  refine ⟨rule.1,?_⟩
  intro eq
  obtain ⟨⟨a,b⟩,c⟩ := rule.2.resolve_left (not_not.mpr eq)
  exact ⟨a,b,c⟩

end ColumnPrice

namespace ColumnPrice
open PrimeWorkshop.Frontier

variable {W : Batch} {S I P : List ℕ}

theorem paid (z : teaches W S) (h : I ∈ W) (p : P.Nodup) (a : P ⊆ core) :
    P.length ≤ (I.flatMap (strikes P)).length := by
  apply cover _ _ _ p
  intro r m
  have pr : r.Prime := (by decide : ∀ q ∈ core, Nat.Prime q) _ (a m)
  obtain ⟨i,b,e⟩ := exc pr ((z.1 I h).2.2 r (a m))
  exact ⟨i,b,List.mem_filter.mpr ⟨m,e⟩⟩

theorem min_others (z : teaches W S) (h : I ∈ W) :
    4 ≤ (I.flatMap (strikes outer)).length :=
  paid z h (P:=outer) (by decide) (by intro i t; simp [outer] at t; simp [core];tauto)

theorem used (z : teaches W S) (h : I ∈ W) (a : i ∈ I) : i ∈ S :=
  (z.2.2 i).mpr ⟨I,h,a⟩

-- Every missed panel has a bill of at least 4+2. No position can pay
-- more than two. Even if repetition is allowed all positions pay in full.
theorem tight (z : teaches W S) {i : ℕ} (hi : i ∈ S) : bill i=2 := by
  obtain ⟨I,h,m⟩ := (z.2.2 i).mp hi
  have v : 1 ≤ (I.flatMap (strikes hinge)).length :=
    paid z h (P:=hinge) (by decide) (by simp [hinge,core])
  have u := min_others z h
  have w := (z.1 I h).1.1
  have x := accounting I (strikes outer) (strikes hinge) 2 2
    (fun _ b => (active z (used z h b)).1)
  exact le_antisymm (active z hi).1 (x.2 (by omega) i m)

theorem full_weight (z : teaches W S) {i : ℕ} (hi : i ∈ S) :
    (strikes six i).length ≤ 1 ∧ (strikes outer i).length + 2*(strikes three i).length ≤ 2 ∧
    ((strikes six i).length=0 ∨ (strikes paired i).length + (strikes extra i).length ≤ 1) :=
  (active z hi).2 (tight z hi)

def extraTrue (P : List ℕ) :=
  P.Nodup ∧ ∀ p ∈ P, p.Prime ∧ p ∉ four

theorem need_cases (z : teaches W S) (a : extraTrue P) :
    P.length ≤ (W.flatMap (rejects P)).length := by
  apply cover _ _ _ a.1
  intro p h
  have ⟨pr,out⟩ := a.2 p h
  have u := mt (z.2.1 p pr).mp out
  push Not at u
  obtain ⟨I,hI,d⟩ := u
  exact ⟨I,hI,List.mem_filter.mpr ⟨h,List.any_eq_true.mpr (exc pr d)⟩⟩

theorem need_stock (z : teaches W S) :
    6 ≤ (S.flatMap (strikes six)).length := by
  have a : extraTrue six := by unfold extraTrue; decide +kernel
  have k : six.length=6 := rfl
  rw [←k]
  apply cover _ _ _ a.1
  intro p h
  have ⟨pr,out⟩ := a.2 p h
  have u := mt (z.2.1 p pr).mp out
  push Not at u
  obtain ⟨I,hI,d⟩ := u
  obtain ⟨i,b,t⟩ := exc pr d
  exact ⟨i,used z hI b,List.mem_filter.mpr ⟨h,t⟩⟩

theorem at_most_one (z : teaches W S) (h : I ∈ W) : (rejects three I).length ≤ 1 := by
  have w := (z.1 I h).1.1
  have u := min_others z h
  have a := (accounting I (strikes outer) (strikes three) 2 2
    (fun _ b => (full_weight z (used z h b)).2.1)).1
  exact (assemble (P:=three) (by decide)).trans (by omega)

theorem four_needed (z : teaches W S) (h : I ∈ W) (cap : S.length≤6) :
    (rejects extra I).length ≤ 1 := by
  have w := (z.1 I h).1.1
  have u : 2 ≤ (I.flatMap (strikes paired)).length :=
    paid z h (P:=paired) (by decide) (by intro i t; simp [paired] at t; simp [core];tauto)
  have x := accounting S (strikes six) (fun _ => []) 0 1
    (fun i m => by simpa using (full_weight z m).1)
  have each (i : ℕ) (v : i ∈ I) :
      (strikes paired i).length + 1*(strikes extra i).length ≤ 1 := by
    have m := used z h v
    have a := x.2 (by have := need_stock z;omega) i m
    have k := (full_weight z m).2.2.resolve_left (by omega)
    simpa using k
  have a := (accounting I (strikes paired) (strikes extra) 1 1 each).1
  exact (assemble (P:=extra) (by decide)).trans (by omega)

theorem prices (z : teaches W S) :
    3 ≤ W.length ∧ 6 ≤ S.length ∧ (4 ≤ W.length ∨ 7 ≤ S.length) := by
  have a := (accounting S (strikes six) (fun _ => []) 0 1
    (fun _ m => by simpa using (full_weight z m).1)).1
  have b := need_stock z
  have c := (accounting W (rejects three) (fun _ => []) 0 1
    (fun _ m => by simpa using at_most_one z m)).1
  have d : 3 ≤ (W.flatMap (rejects three)).length :=
    need_cases z (P:=three) (by unfold extraTrue; decide +kernel)
  refine ⟨by omega,by omega,?_⟩
  by_cases cap : S.length ≤ 6
  · have f := (accounting W (rejects extra) (fun _ => []) 0 1
      (fun _ m => by simpa using four_needed z m cap)).1
    have g : 4 ≤ (W.flatMap (rejects extra)).length :=
      need_cases z (P:=extra) (by unfold extraTrue; decide +kernel)
    omega
  omega

end ColumnPrice
