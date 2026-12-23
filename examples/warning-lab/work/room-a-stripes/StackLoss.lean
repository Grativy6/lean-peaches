import ForcedPair

noncomputable section
namespace Stripes.Lift
open Polynomial

theorem compose_disk (P : ℤ[X]) (a d b n : ℕ) :
    onDisk b n (onDisk a d P) = onDisk (a+2^d*b) (d+n) P := by
  simp only [onDisk,comp_assoc,add_comp,C_comp,mul_comp,X_comp,pow_add]
  push_cast
  simp only [C_add,C_mul,C_pow]
  congr 1
  ring

theorem zeros (P : ℤ[X]) {p q : ℕ} (le : p ≤ q) :
    gap (onDisk 0 q P) ≤ gap (onDisk 0 p P) := by
  have h := along (onDisk 0 p P) 0 (q-p) (Nat.two_pow_pos _)
  rw [compose_disk,mul_zero,add_zero,Nat.add_sub_of_le le] at h
  exact h

/-- The centre A has exactly r final zeros. Thus the new loss falls
    in the child whose next bit is one. The all-zero child stays free
    to contain every later loss. -/
theorem side (P : ℤ[X]) {r d : ℕ} (inside : A r < 2^d)
    (lost : loss P (A r) d = 2) : 2 ≤ gap (onDisk (J r) (r+1) P) := by
  have le := r_lt_L r
  have lt : L r < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_right (2^L r) (J r)).trans_lt inside)
  have bound : 2^(L r-(r+1)) < 2^(d-(r+1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h := along (onDisk (J r) (r+1) P) _ _ bound
  rw [compose_disk,← pow_add,Nat.add_sub_of_le le,Nat.add_sub_of_le (by omega : r+1 ≤ d),
    add_comm (J r),← A] at h
  apply le_trans _ h
  apply lost_at
  unfold SplitAt
  unfold loss at lost
  omega

theorem accumulate (P : ℤ[X]) {r d p h : ℕ} (later : r < p)
    (inside : A r < 2^d) (lost : loss P (A r) d = 2)
    (deep : 2*h ≤ gap (onDisk 0 p P)) :
    2*(h+1) ≤ gap (onDisk 0 r P) := by
  have left := deep.trans (zeros P later)
  have right := side P inside lost
  have step := gap_step (onDisk 0 r P)
  simp only [nesting,mul_zero,mul_one,zero_add] at step
  rw [Nat.mul_succ]
  exact (Nat.add_le_add left right).trans step

theorem stack (h : ℕ) {r b : ℕ} (start : 5 ≤ r) (small : b < 2^r) :
    ∃ p R : ℕ, r ≤ p ∧ R < 2^p ∧
      ∀ k : ℕ, k%2^p = R →
        k%2^r = b ∧ 2*h ≤ gap (onDisk 0 r (segment k k)) := by
  induction h generalizing r b with
  | zero => exact ⟨r,b,le_rfl,small,fun _ eq => ⟨eq,by simp⟩⟩
  | succ h ih =>
    obtain ⟨p,u,d,after,fits,_,inside,g⟩ := force start small
    obtain ⟨q,R,le,lt,f⟩ := ih (start.trans after.le) fits
    refine ⟨q,R,after.le.trans le,lt,?_⟩
    intro k rem
    obtain ⟨earlier,deep⟩ := f k rem
    obtain ⟨base,lost⟩ := g k earlier
    exact ⟨base,accumulate _ after inside lost deep⟩

/-- The conclusion works inside every starting residue, including
    modulus one. Refine to at least five prescribed bits if necessary. -/
theorem arbitrarily_many (h r : ℕ) {b : ℕ} (small : b < 2^r) :
    ∃ p R : ℕ, r ≤ p ∧ R < 2^p ∧
      ∀ k : ℕ, k%2^p = R → k%2^r = b ∧ 2*h ≤ gap (segment k k) := by
  let e := max 5 r
  have le : r ≤ e := le_max_right _ _
  obtain ⟨p,R,after,fits,hits⟩ := stack h (le_max_left 5 r)
    (small.trans_le (Nat.pow_le_pow_right (by decide) le))
  refine ⟨p,R,le.trans after,fits,?_⟩
  intro k rem
  obtain ⟨base,high⟩ := hits k rem
  refine ⟨?_,high.trans (along _ _ _ (Nat.two_pow_pos _))⟩
  rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow _ le),base,Nat.mod_eq_of_lt small]

end Stripes.Lift
