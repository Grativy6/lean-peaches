import TopTwo

namespace Short
open Finset

/-- Distinct low words. There is no bound on the rows themselves. -/
def Apart (w : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (2:ℤ)^(w+1) ∣ (x:ℤ)-y

theorem strip {x y : ℤ} {w r : ℕ}
    (h : ¬ (2:ℤ)^(w+1) ∣ x) (e : (2:ℤ)^(r+w) ∣ x*y) : (2:ℤ)^r ∣ y := by
  induction w generalizing x with
  | zero =>
    rw [pow_one] at h
    exact (Int.prime_two.coprime_iff_not_dvd.mpr h).pow_left.dvd_of_dvd_mul_left e
  | succ w ih =>
    by_cases p : 2 ∣ x
    · obtain ⟨z,rfl⟩ := p
      rw [pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at h
      rw [←Nat.add_assoc,pow_succ',mul_assoc,mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at e
      exact ih h e
    · apply (Int.prime_two.coprime_iff_not_dvd.mpr p).pow_left.dvd_of_dvd_mul_left
      exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) e

def paid (s : Finset ℕ) (f : ℕ → ℤ) (r : ℕ) := ∀ x ∈ s, (2:ℤ)^r ∣ f x

theorem peel {d w r t : ℕ} {s : Finset ℕ} {b f}
    (P : shape (d+2) 1 b f) (H : paid s f (r+(d+1)*w))
    (A : Apart w s) (mem : t ∈ s) :
    ∃ g, shape (d+1) 1 (b+t) g ∧ paid (s.erase t) g (r+d*w) ∧ Apart w (s.erase t) := by
  obtain ⟨g,G,e⟩ := P.2 t
  rw [one_mul] at G
  refine ⟨g,G,?_,fun x hx y hy => A x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
  intro x hx
  obtain ⟨nx,inX⟩ := mem_erase.mp hx
  apply strip (A x inX t mem nx)
  rw [←e,add_assoc,←Nat.succ_mul]
  exact dvd_sub (H _ inX) (H _ mem)

theorem line {b f} (P : shape 1 1 b f) (x : ℕ) : f x=b+x := by
  obtain ⟨g,G,e⟩ := P.2 0
  have a := e x
  rw [P.1 rfl,show g x = 1 from G x] at a
  omega

/-- Remove any node other than the two being compared. -/
theorem together {d w r x y : ℕ} {s : Finset ℕ} {b f}
    (P : shape (d+1) 1 b f) (H : paid s f (r+d*w)) (A : Apart w s)
    (many : d+1 < s.card) (X : x ∈ s) (Y : y ∈ s) : (2:ℤ)^r ∣ (x:ℤ)-y := by
  induction d generalizing s b f with
  | zero =>
    simp only [zero_mul,add_zero] at H
    have eq : (x:ℤ)-y=f x-f y := by rw [line P,line P]; ring
    rw [eq]
    exact dvd_sub (H _ X) (H _ Y)
  | succ d ih =>
    have small : (insert x ({y} : Finset ℕ)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    obtain ⟨t,T,u⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt (by omega : 2 < s.card))
    simp at u
    obtain ⟨g,G,F,D⟩ := peel P H A T
    exact ih G F D (by rw [card_erase_of_mem T]; omega)
      (mem_erase.mpr ⟨Ne.symm u.1,X⟩) (mem_erase.mpr ⟨Ne.symm u.2,Y⟩)

/-- Once all samples agree modulo the residual power, replace each by x
    in the linear coefficient accumulated during division. -/
theorem diagonal {d w r x : ℕ} {s : Finset ℕ} {b f}
    (P : shape (d+1) 1 b f) (H : paid s f (r+d*w)) (A : Apart w s)
    (many : d < s.card) (same : ∀ t ∈ s, (2:ℤ)^r ∣ (x:ℤ)-t) :
    (2:ℤ)^r ∣ b + (↑d+1)*(x:ℤ) := by
  induction d generalizing s b f with
  | zero =>
    obtain ⟨t,T⟩ := card_pos.mp many
    have h := H t T
    rw [line P,zero_mul,add_zero] at h
    simpa using dvd_add h (same t T)
  | succ d ih =>
    obtain ⟨t,T⟩ := card_pos.mp (by omega : 0 < s.card)
    obtain ⟨g,G,F,D⟩ := peel P H A T
    have C := ih G F D (by rw [card_erase_of_mem T];omega)
      (fun y Y => same y (mem_of_mem_erase Y))
    convert dvd_add C (same t T) using 1
    push_cast
    ring

end Short
