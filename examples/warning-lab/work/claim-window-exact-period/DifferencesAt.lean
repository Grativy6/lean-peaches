import Anchor
import OddFrontier

namespace Window.Periods
open Window.K Window.Center

/-- We compare n and n+D through w consecutive count readings. -/
def Agree (m k D n : ℕ) := ways (n+D) k ≡ ways n k [MOD m]
def Run (m k D n w : ℕ) := ∀ i<w, Agree m k D (n+i)
def Tail (m k D n : ℕ) := ∀ r≥n, Agree m k D r
def Vanishes (m k D : ℕ) := ∀ j, 0<j → j≤k → m∣D.choose j

variable {m k D n w : ℕ}

theorem down (e : Agree m (k+1) D n) :
    Agree m (k+1) D (n+1) ↔ Agree m k D n := by
  unfold Agree
  rw [Nat.add_right_comm n 1,ways,ways]
  exact Nat.ModEq.add_iff_left e

theorem across (e : Agree m k D n) :
    Agree m (k+1) D (n+1) ↔ Agree m (k+1) D n := by
  unfold Agree
  rw [Nat.add_right_comm n 1,ways,ways]
  exact Nat.ModEq.add_iff_right e

theorem shorten (h : Run m (k+1) D n (w+1)) : Run m k D n w := by
  intro i hi
  apply (down (h i (by omega))).mp
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem constant (e : ∀ x, Agree m k D x) (n : ℕ) :
    Agree m (k+1) D n ↔ Agree m (k+1) D 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (across (e n)).trans ih

theorem inspect_zero (e : Agree m k D 0) :
    Agree m (k+1) D 0 ↔ m∣D.choose (k+1) := by
  unfold Agree at *
  rw [increment,increment,e.add_iff_left,standard_choose,standard_choose,
    Nat.zero_add,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ _),Nat.modEq_zero_iff_dvd]

theorem test (m k D : ℕ) :
    (∀ x, Agree m k D x) ↔ Vanishes m k D := by
  induction k with
  | zero =>
    simp [Agree,zero_limit,Nat.ModEq,Vanishes];omega
  | succ k ih =>
    constructor
    · intro h j hj hi
      have low (x : ℕ) := (down (h x)).mp (h (x+1))
      rcases Nat.eq_or_lt_of_le hi with rfl|l
      · exact (inspect_zero (low 0)).mp (h _)
      exact ih.mp low j hj (by omega)
    · intro h x
      have low := ih.mpr (fun j a b => h j a (by omega))
      rw [constant low x,inspect_zero (low 0)]
      exact h _ (by omega) le_rfl

theorem finite_test (h : Run m k D n k) : ∀ x, Agree m k D x := by
  induction k with
  | zero => intro x;simp [Agree,zero_limit,Nat.ModEq]
  | succ k ih =>
    have low := ih (shorten h)
    have hit : Agree m (k+1) D n := h 0 (by omega)
    intro x
    exact (constant low x).mpr ((constant low n).mp hit)

theorem tail_iff (m k D n : ℕ) : Tail m k D n ↔ Vanishes m k D := by
  constructor
  · intro h
    exact (test ..).mp (finite_test (n:=n) (fun _ _ => h _ (Nat.le_add_right _ _)))
  · exact fun h x _ => (test ..).mpr h x

theorem run_iff (m k D n : ℕ) : Run m k D n k ↔ Vanishes m k D :=
  ⟨fun h => (test ..).mp (finite_test h),fun h _ _ => (test ..).mpr h _⟩

/-- If the first failed column is j, only k-j+1 readings can be needed. -/
theorem first_difference {j : ℕ} (le : j≤k) (p : 0<j)
    (low : Vanishes m (j-1) D) (bad : ¬m∣D.choose j) :
    ¬Run m k D n (k-j+1) := by
  induction k,le using Nat.le_induction with
  | base =>
    intro h
    have a : Agree m j D n := h 0 (by omega)
    cases j with
    | zero => omega
    | succ j =>
      have e := (test m j D).mpr low
      exact bad ((inspect_zero (e 0)).mp ((constant e n).mp a))
  | succ k le ih =>
    rw [show k+1-j+1=k-j+1+1 by omega]
    exact mt shorten ih

end Window.Periods
