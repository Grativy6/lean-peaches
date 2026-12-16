import TwoPairs

/-! The first list must protect every two addresses from different
pairs. It must also withstand delivery of only one intact pair. -/
namespace Mailing
open Finset

def wt (m : Batch) (i : Name) := m (i,false) + m (i,true)
def guard (m : Batch) (z : ℕ) := ∀ x y : Slot, x.1 ≠ y.1 → z ≤ m x + m y
def limit (a : ℕ) := (a+2)/3
def safe (a z : ℕ) := 3*z ≤ 2*(a/2)

theorem omitted (m : Batch) (x y : Slot) (ne : x.1 ≠ y.1) :
    missed m (hide x y) = m x + m y := by
  have h : x ≠ y := fun eq => ne (congrArg Prod.fst eq)
  have point (t) : (if hide x y t then 0 else m t) =
      (if x = t then m x else 0) + (if y = t then m y else 0) := by
    by_cases a : x = t
    · subst t; simp [hide,Ne.symm h]
    by_cases b : y = t
    · subst t; simp [hide,h]
    simp [hide,a,b,Ne.symm a,Ne.symm b]
  simp only [missed,point,sum_add_distrib]
  simp

theorem missed_two {m : Batch} {k : Mask} {x y : Slot}
    (ne : x.1 ≠ y.1) (a : k x = false) (b : k y = false) :
    m x + m y ≤ missed m k := by
  rw [←omitted m x y ne]
  apply sum_le_sum
  intro t _
  by_cases l : t = x
  · subst t; simp [hide,a]
  by_cases r : t = y
  · subst t; simp [hide,b]
  simp [hide,l,r]

theorem covered {m : Batch} {z : ℕ} (bound : guard m z) {k : Mask}
    (less : missed m k < z) (w : World) : solved (child full k w) := by
  intro u v p q
  by_contra neq
  obtain ⟨a,b,left,right⟩ := different u v neq
  have silentAt (x : Slot) (diff : yes u x ≠ yes v x) : k x = false := by
    cases eq : k x with
    | false => rfl
    | true => exact (diff ((p.2 x eq).trans (q.2 x eq).symm)).elim
  have t := (bound (u.1,a) (v.1,b) neq).trans
    (missed_two (m:=m) neq (silentAt _ left) (silentAt _ right))
  omega

theorem guard_needed {r d h : ℕ} {m : Batch} (len : size m ≤ h)
    (more : ∀ k w, missed m k < d → wins r (child full k w) (d-missed m k) (h-size m)) :
    guard m (size m + d - h) := by
  intro x y ne
  have bound := retained_le len more (hidden x y ne)
  have sum := partition m (hide x y)
  rw [omitted m x y ne] at sum
  omega

theorem capacity {m : Batch} {z : ℕ} (bound : guard m z) : safe (size m) z := by
  have pair (i j : Name) (ne : i ≠ j) :
      z ≤ min (m (i,false)) (m (i,true)) + min (m (j,false)) (m (j,true)) := by
    have p (a b : Bool) := bound (i,a) (j,b) ne
    have u := p false false
    have v := p false true
    have x := p true false
    have y := p true true
    omega
  have a := pair 0 1 (by decide)
  have b := pair 0 2 (by decide)
  have c := pair 1 2 (by decide)
  unfold safe
  rw [mass_pair]
  omega

theorem max_wt (m : Batch) : ∃ i, limit (size m) ≤ wt m i := by
  by_contra! h
  have a := h 0
  have b := h 1
  have c := h 2
  simp only [limit,wt,mass_pair] at a b c
  omega

theorem heard_whole (m : Batch) (i : Name) : heard m (whole i) = wt m i := by
  unfold heard wt whole
  rw [Fintype.sum_prod_type]
  fin_cases i <;> simp <;> omega

theorem weight_bound {m : Batch} {k : Mask} {i : Name}
    (sub : ∀ x, k x = true → x.1 = i) : heard m k ≤ wt m i := by
  rw [←heard_whole]
  apply sum_le_sum
  intro x _
  cases eq : k x
  · simp
  simp [whole,sub x eq]

end Mailing
