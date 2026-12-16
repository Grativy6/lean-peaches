import Endpoints

/-! Six attempts and up to two visible blanks. The first list is
precommitted. Can we still choose the rest after seeing its replies? -/
namespace Mailing

def apart (m : Batch) := ∀ i, wt m i ≤ 1
def complete (m : Batch) (i : Name) := 1 ≤ m (i,false) ∧ 1 ≤ m (i,true)
def twice (m : Batch) :=
  (complete m 0 ∧ complete m 1) ∨ (complete m 0 ∧ complete m 2) ∨
  (complete m 1 ∧ complete m 2)

theorem all_size (m : Batch) : size m = wt m 0 + wt m 1 + wt m 2 := mass_pair m

theorem two_whole (m : Batch) : guard m 1 ↔ twice m := by
  constructor
  · intro ok
    have pair (i j : Name) (ne : i ≠ j) : complete m i ∨ complete m j := by
      have step (a b : Bool) := ok (i,a) (j,b) ne
      have p := step false false
      have q := step false true
      have r := step true false
      have t := step true true
      unfold complete
      omega
    have p := pair 0 1 (by decide)
    have q := pair 0 2 (by decide)
    have v := pair 1 2 (by decide)
    unfold twice
    tauto
  intro both
  rintro ⟨i,a⟩ ⟨j,b⟩ diff
  have use (z : Name) (h : complete m z) (t : Bool) : 1 ≤ m (z,t) := by
    cases t
    · exact h.1
    exact h.2
  have c : complete m i ∨ complete m j := by
    change i ≠ j at diff
    have : ∀ x y : Name, x ≠ y → (x=0 ∨ x=1 ∨ y=0 ∨ y=1) ∧
        (x=0 ∨ x=2 ∨ y=0 ∨ y=2) ∧ (x=1 ∨ x=2 ∨ y=1 ∨ y=2) := by decide
    obtain ⟨p,q,r⟩ := this i j diff
    rcases both with ab|ac|bc
    · rcases p with rfl|rfl|rfl|rfl <;> tauto
    · rcases q with rfl|rfl|rfl|rfl <;> tauto
    · rcases r with rfl|rfl|rfl|rfl <;> tauto
  rcases c with x|y
  · exact (use i x a).trans (Nat.le_add_right ..)
  exact (use j y b).trans (Nat.le_add_left ..)

theorem four_sizes {m : Batch} (len : size m = 4) (whole : twice m) :
    (∀ i, wt m i ≤ 2) ∧ ∃ i, wt m i = 0 := by
  rw [all_size] at len
  have cost (i) (h : complete m i) : 2 ≤ wt m i := by
    unfold complete at h
    unfold wt
    omega
  constructor
  · intro i
    rcases whole with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    all_goals
      have l := cost _ a
      have r := cost _ b
      fin_cases i <;> simp <;> omega
  rcases whole with ab|ac|bc
  · exact ⟨2,by have := cost _ ab.1; have := cost _ ab.2; omega⟩
  · exact ⟨1,by have := cost _ ac.1; have := cost _ ac.2; omega⟩
  exact ⟨0,by have := cost _ bc.1; have := cost _ bc.2; omega⟩

theorem postcard_iff (m : Batch) :
    starts 0 3 3 m ↔
    ((size m = 2 ∨ size m = 3) ∧ apart m) ∨ (size m = 4 ∧ twice m) := by
  rw [first_iff,rule]
  constructor
  · rintro ⟨fit,last⟩
    have price := first_bound fit
    simp only [admissible,Nat.mul_zero,Nat.zero_add,Nat.one_mul,safe,limit] at price
    unfold safe at last
    by_cases four : size m = 4
    · right
      refine ⟨four,(two_whole _).mp ?_⟩
      have t := fit.2.1
      rwa [four] at t
    left
    have len : size m = 2 ∨ size m = 3 := by omega
    refine ⟨len,?_⟩
    intro i
    have b := fit.2.2 i
    norm_num at b
    omega
  rintro (⟨len,sparse⟩|⟨len,whole⟩)
  · refine ⟨⟨by omega,?_,?_⟩,?_⟩
    · intro x y ne
      omega
    · intro i
      have := sparse i
      norm_num
      omega
    · unfold safe
      omega
  have both := four_sizes len whole
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · rw [len]
    exact (two_whole _).mpr whole
  · intro i
    have := both.1 i
    norm_num
    omega
  · rw [len]
    unfold safe
    decide +kernel

theorem cannot_extend {m n : Batch} (a : starts 0 3 3 m) (three : size m = 3)
    (four : size n = 4) (add : ∀ x, m x ≤ n x) : ¬starts 0 3 3 n := by
  intro ok
  have sparse := ((postcard_iff _).mp a).resolve_right (by rintro ⟨h,_⟩; omega)
  have whole := ((postcard_iff _).mp ok).resolve_left (by rintro ⟨h,_⟩; omega)
  obtain ⟨i,miss⟩ := (four_sizes four whole.2).2
  have a0 := sparse.2 0
  have a1 := sparse.2 1
  have a2 := sparse.2 2
  rw [all_size] at three
  have smaller : wt m i ≤ wt n i := Nat.add_le_add (add _) (add _)
  have z : wt m i = 0 := Nat.eq_zero_of_le_zero (smaller.trans_eq miss)
  fin_cases i <;> simp at z <;> omega

#print axioms cannot_extend
end Mailing
