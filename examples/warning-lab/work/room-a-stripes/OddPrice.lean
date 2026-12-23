import FirstTriple
import ValueCover

noncomputable section
namespace Stripes.Flow
open Density Frequency Phase Window.Settling Window.Roots Polynomial
open scoped Classical

variable {k a d N r t : ℕ}

theorem earliest (bad : ¬ NoEvent k t N) :
    ∃ d a, 4 ≤ d ∧ d < N ∧ NoEvent k t d ∧ Event k 0 t a d := by
  have ex : ∃ d, ∃ a, 4 ≤ d ∧ d < N ∧ Event k 0 t a d := by
    unfold NoEvent at bad
    push Not at bad
    exact bad
  obtain ⟨a,lo,hi,h⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,a,lo,hi,?_,h⟩
  intro i b start lt hit
  exact Nat.find_min ex lt ⟨b,start,lt.trans hi,hit⟩

theorem forbidden (check : LocalChecks k) (lo : a < 2^d)
    (depth : d < 1574122160956548404565) :
    loss (cleared k) a d=0 ∨ loss (cleared k) a d=2 := by
  apply safe_split check lo
  by_contra bad
  obtain ⟨i,b,st,lt,none,event⟩ := earliest bad
  have := first_cost check st none event
  omega

def spanBits (r : ℕ) := 2^64+8*r

theorem order_room (large : 72 ≤ r) :
    3*(4*r+2+spanBits r*(2*r)) < 2*2^r := by
  induction r,large using Nat.le_induction with
  | base => decide
  | succ n ge ih =>
    rw [pow_succ,←mul_assoc 2 (2^n) 2]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    unfold spanBits
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ge
    nlinarith [Nat.zero_le (u^2)]

def minDepth (r : ℕ) := (2^r-1)/3

theorem uniform_order (large : 72 ≤ r) :
    r+spanBits r*(2*r) < 2*minDepth r-3*r := by
  have := order_room large
  unfold minDepth
  omega

theorem odd_event (check : LocalChecks k) (odd : Odd (k-(places k).card)) :
    ∃ d a, d < horizon k ∧ 1574122160956548404565 ≤ d ∧ 2^72 ≤ a ∧ a ≤ k ∧
      a ≤ 3*(d+1) ∧ a < 2^d ∧ symbol k a d=3 ∧ symbol k a (d+1)=0 ∧
      (let r := Nat.log 2 a
       r+spanBits r*(2*r) < 2*d-3*r) := by
  have bad : ¬NoTriple k (horizon k) :=
    fun safe => Nat.not_even_iff_odd.mpr odd (safe_even check safe)
  obtain ⟨i,b,start,hi,none,event⟩ := earliest bad
  obtain ⟨three,high,le,rate⟩ := first_cost check start none event
  refine ⟨i,b,hi,by omega,high,le,rate,event.1,three,event.2.2.2,?_⟩
  have big := Nat.le_log_of_pow_le (by decide) high
  have room := order_room big
  have fit := Nat.pow_log_le_self 2 (by omega : b ≠ 0)
  dsimp only
  omega

/-- If a polynomial for a parity class of H_a has the stated degree
    and order, the linear moment test at this first transition forces
    at most 2r words. Inputs here have already had the parity bit removed. -/
theorem narrow_words {P : ℤ[X]} {g u m : ℕ}
    (layer : Layer P u m) (base : u ≤ g+r) (degree : m ≤ 2*r)
    (space : r+spanBits r*(2*r) < 2*d-3*r) :
    ∃ S : Finset ℕ, S.card ≤ 2*r ∧
      ∀ n : ℕ, (2:ℤ)^(g+(2*d-3*r)) ∣ P.eval (n:ℤ) → n%2^(spanBits r) ∈ S := by
  have := Nat.mul_le_mul_left (spanBits r) degree
  obtain ⟨S,cap,go⟩ := cover (s:=spanBits r) (M:=g+(2*d-3*r)) layer (by omega)
  exact ⟨S,cap.trans degree,go⟩

end Stripes.Flow
