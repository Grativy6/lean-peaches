import EveryEnding
import ValueCover

noncomputable section
namespace Stripes.Frequency
open Window.Roots Polynomial

def bits (r : ℕ) := 2^(r/2)+8*r

theorem half_cost {r : ℕ} (lo : 50 ≤ r) :
    5*r*(r+1) < 2^(r/2) := by
  have step (m : ℕ) (big : 25 ≤ m) : 5*(2*m+1)*(2*m+2) < 2^m := by
    induction m,big using Nat.le_induction with
    | base => decide
    | succ m ge ih =>
      rw [pow_succ]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
      nlinarith [Nat.zero_le (m^2)]
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (by omega : r ≤ 2*(r/2)+1))
    (by omega)) (step (r/2) (by omega))

theorem bits_cost {r : ℕ} (lo : 50 ≤ r) :
    (1+3*r+bits r*(2*r))*(r+1) < 2^r := by
  have small := half_cost lo
  have size : 8*r ≤ 2^(r/2) := by nlinarith
  have le : 1+3*r+bits r*(2*r) ≤ 5*r*2^(r/2) := by
    unfold bits
    have bound := Nat.mul_le_mul_right r size
    nlinarith
  calc
    _ ≤ 5*r*2^(r/2)*(r+1) := Nat.mul_le_mul_right _ le
    _ = 5*r*(r+1)*2^(r/2) := by ring
    _ < 2^(r/2)*2^(r/2) := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
    _ ≤ 2^r := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem deep_order {b k e s c D : ℕ} (rule : Scale b s c D e)
    (wide : 50 ≤ s) (rem : k%2^e=b)
    (changed : k-(places k).card ≠ b-(places b).card) :
    ∃ i a, D ≤ i ∧ i < Phase.horizon k ∧ 2^s ≤ a ∧ a ≤ k ∧ Seed k a i ∧
      (let r := Nat.log 2 a
       r+bits r*(2*r) < i-2*r) := by
  obtain ⟨i,a,lo,hi,big,small,seed⟩ := (changed_ending rule rem changed).2
  refine ⟨i,a,lo,hi,big,small,seed,?_⟩
  have large := wide.trans (Nat.le_log_of_pow_le (by decide) big)
  have pa : 2^(Nat.log 2 a) ≤ a := Nat.pow_log_le_self 2 (by
    have := Nat.two_pow_pos s
    omega)
  have h := Nat.lt_of_mul_lt_mul_right
    ((bits_cost large).trans_le (pa.trans (seed_small seed).2))
  dsimp only
  omega

/-- An explicit scale, linear in s before the final square.
    The selected set of inputs contains b itself. -/
theorem automatic_scale (b s c : ℕ) (wide : 50 ≤ s) (price : (b+1).factorial < 2^c) :
    let D := Phase.horizon b+c+(b+1)*s
    ∀ e, D^2 < e → b < 2^e ∧ Scale b s c D e := by
  let D := Phase.horizon b+c+(b+1)*s
  change ∀ e, D^2 < e → b < 2^e ∧ Scale b s c D e
  intro e read
  have deep : c+s*b ≤ D := by unfold D;nlinarith
  have size : s ≤ D := by unfold D;nlinarith
  have top : b < e := by nlinarith
  exact ⟨top.trans Nat.lt_two_pow_self,
    square_scale (by unfold D;omega) price (by omega) size deep read⟩

theorem thin_cover {r u m t g : ℕ} {P : ℤ[X]}
    (layer : Layer P u m) (degree : m ≤ 2*r) (base : u ≤ g+r)
    (room : r+bits r*(2*r) < t) :
    ∃ S : Finset ℕ, S.card ≤ 2*r ∧
      ∀ x : ℕ, (2:ℤ)^(g+t) ∣ P.eval (x:ℤ) → x%2^(bits r) ∈ S := by
  have le := Nat.mul_le_mul_left (bits r) degree
  obtain ⟨S,small,keep⟩ := cover (s:=bits r) (M:=g+t) layer (by omega)
  exact ⟨S,small.trans degree,keep⟩

end Stripes.Frequency
