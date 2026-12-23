import BinomialRoom

namespace Stripes.Lift
open Finset

/-- Include enough indices for the tail argument without ever
    needing a cutoff depending on the final allowance k. -/
def indices (r : ℕ) := (range (2*A r+1)).erase (A r)

theorem full_range (r : ℕ) : range (2^L r) ⊆ indices r := by
  intro i hi
  have h := mem_range.mp hi
  have le : 2^L r ≤ A r := Nat.le_add_right _ _
  exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩

def second (r : ℕ) (s : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ s, w k i * (den r s i)^2

variable {r t k i : ℕ} {s : Finset ℕ}

theorem term_order (C : Setting r t s) (mem : i ∈ s) (diff : i ≠ J r) :
    (2:ℤ)^(J r+2*t+1) ∣ w k i * (den r s i)^2 := by
  have pos := J_pos r
  by_cases z : i=0
  · subst i
    rw [pow_two]
    apply dvd_mul_of_dvd_right
    exact dvd_trans (pow_dvd_pow _ (by omega)) (C.zero_cost.mul C.zero_cost).lower
  have out : i ≠ A r := by intro eq;exact C.avoid (eq ▸ mem)
  obtain ⟨u,d⟩ := OrderTwo.exists_of_ne (show (A r:ℤ)-i ≠ 0 by omega)
  obtain ⟨v,h⟩ := OrderTwo.exists_of_ne (den_ne C.avoid i)
  have prod := d.mul h
  rw [exchange C.has mem] at prod
  have same := prod.unique ((OrderTwo.pow _).mul C.order)
  have bound := other_order (by omega) diff out d
  have le := log_bound (by omega : 0 < i)
  rw [pow_two]
  apply dvd_trans _ (mul_dvd_mul (show (2:ℤ)^i ∣ w k i from
    dvd_mul_of_dvd_left (OrderTwo.signed_pow _).lower _) (h.mul h).lower)
  rw [← pow_add]
  exact pow_dvd_pow _ (by unfold L at same;omega)

theorem second_order (C : Setting r t s) (special : OrderTwo (J r) (w k (J r))) :
    OrderTwo (J r+2*t) (second r s k) := by
  rw [second,← add_sum_erase s (fun i => w k i * (den r s i)^2) C.has]
  apply OrderTwo.add
  · rw [two_mul,pow_two]
    exact special.mul (C.order.mul C.order)
  · apply dvd_sum
    intro i hi
    exact term_order C (mem_erase.mp hi).2 (mem_erase.mp hi).1

/-- The exact three leading orders and the inequalities needed for a
    two-degree drop at A modulo 2^d, all on one representative class. -/
structure Site (r t d μ ε k : ℕ) : Prop where
  context : Setting r t (indices r)
  deep : r < d
  within : A r < 2^d
  digit : ε ≤ 1
  tail : μ+2 ≤ 2*A r
  cubic : 3*(t+L r)+μ+2 ≤ 3*d+3*t
  constant : OrderTwo (μ+ε) (w k (A r))
  linear : OrderTwo (t+L r+μ+ε) (2^d * regular r (indices r) k)
  square : OrderTwo (2*(t+L r)+μ) ((2:ℤ)^(2*d) * second r (indices r) k)

theorem site_exists {b : ℕ} (start : 5 ≤ r) (small : b < J r) :
    ∃ p R t d μ ε : ℕ, r < p ∧ R < 2^p ∧
      ∀ k : ℕ, k%2^p = R → k%J r = b ∧ Site r t d μ ε k := by
  have JA := J_lt_A r
  obtain ⟨t,C⟩ := setting_for_range (by omega : 0 < r) (by omega : J r ≤ 2*A r)
  have setting : Setting r t (indices r) := C
  obtain ⟨u,lo,hi,choose⟩ := available start setting (full_range r) small
  let d := (A r+u+r)/2
  let ε := (A r+u+r)%2
  let N := d+ε-J r
  let μ := 2*d-J r-2*r
  have parity : 2*d+ε=A r+u+r := Nat.div_add_mod _ _
  have digit : ε ≤ 1 := by unfold ε;omega
  have low : L r = J r+r := rfl
  have height : 2*L r+J r ≤ A r := Nat.add_le_add_right (Nat.mul_le_pow (by decide) _) _
  have strong : 2*J r+r+2 ≤ d := by omega
  have after : u < N := by unfold N;omega
  have inside : A r < 2^d := by
    have j := J_lt_high r
    have e : 2^(L r+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at e
    unfold A
    omega
  obtain ⟨R,bound,get⟩ := choose N after
  refine ⟨N+1,R,t,d,μ,ε,by omega,bound,?_⟩
  intro x h
  have results := get x h
  refine ⟨results.low,setting,by omega,inside,digit,?_,?_,?_,?_,?_⟩
  · unfold μ
    omega
  · unfold μ
    omega
  · rw [show μ+ε=A r+(u-L r) by unfold μ;omega]
    exact results.weight
  · rw [show t+L r+μ+ε=d+Setting.width r t N by unfold Setting.width μ N;omega]
    exact (OrderTwo.pow _).mul results.reg
  · rw [show 2*(t+L r)+μ=2*d+(J r+2*t) by unfold μ;omega]
    exact (OrderTwo.pow _).mul (second_order setting results.special)

end Stripes.Lift
