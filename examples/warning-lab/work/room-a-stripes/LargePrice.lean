import FourPlateau
import ValueCover

noncomputable section
namespace Stripes.Frequency
open Density Window.Roots Polynomial

def width (r : ℕ) := 220000000000+8*r

theorem width_cost {r : ℕ} (lo : 50 ≤ r) :
    (1+3*r+width r*(2*r))*(r+1) < 2^r := by
  induction r,lo using Nat.le_induction with
  | base => decide
  | succ r big ih =>
    rw [pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le big
    unfold width
    nlinarith [Nat.zero_le (u^3), Nat.zero_le (u^2)]

theorem required_order {k a i : ℕ} (seed : Seed k a i) (big : 2^50 ≤ a) :
    let r := Nat.log 2 a
    r+width r*(2*r) < i-2*r := by
  let r := Nat.log 2 a
  have lo : 50 ≤ r := Nat.le_log_of_pow_le (by decide) big
  have pa : 2^r ≤ a := Nat.pow_log_le_self 2 (by omega)
  have lt := (width_cost lo).trans_le (pa.trans (seed_small seed).2)
  have h : 1+3*r+width r*(2*r) < i+1 := Nat.lt_of_mul_lt_mul_right lt
  dsimp only
  unfold r at *
  omega

theorem necessary_order {k : ℕ} (rem : k%2^52=1082027908414798)
    (more : (places k).card+4 < k) :
    ∃ i a, i < Phase.horizon k ∧ 2^50 ≤ a ∧ a ≤ k ∧ Seed k a i ∧
      (let r := Nat.log 2 a
       r+width r*(2*r) < i-2*r) := by
  obtain ⟨i,a,_,lt,big,h⟩ := extra_seed rem more
  exact ⟨i,a,lt,big,(seed_small h).1,h,required_order h big⟩

/-- Applying this to a cleared, truncated H_a still requires its
    low-degree and common-order bounds. Those are written separately. -/
theorem large_cover {r u m t g : ℕ} {P : ℤ[X]}
    (layer : Layer P u m) (degree : m ≤ 2*r) (base : u ≤ g+r)
    (room : r+width r*(2*r) < t) :
    ∃ S : Finset ℕ, S.card ≤ 2*r ∧
      ∀ x : ℕ, (2:ℤ)^(g+t) ∣ P.eval (x:ℤ) → x%2^(width r) ∈ S := by
  have le := Nat.mul_le_mul_left (width r) degree
  obtain ⟨S,small,keep⟩ := cover (s:=width r) (M:=g+t) layer (by omega)
  exact ⟨S,small.trans degree,keep⟩

end Stripes.Frequency
