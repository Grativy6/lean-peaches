import NoPeriod
import RootDensity

namespace Stripes.Density
open Window.Roots Filter Topology

/-- In any prescribed progression, both phenomena occur at once on
    every member of one further progression, beyond the requested start. -/
theorem many_but_small (m a h start : ℕ) (modulus : 0 < m) {ε : ℝ} (pos : 0 < ε) :
    ∃ b d : ℕ, start < b ∧ 0 < d ∧ m ∣ d ∧
      ∀ i : ℕ,
        let k := b+d*i
        k ≡ a [MOD m] ∧ (places k).card + 2*h ≤ k ∧
        ((k-(places k).card:ℕ):ℝ) < ε*k := by
  obtain ⟨N,after⟩ := eventually_atTop.mp (missing_fraction.eventually (gt_mem_nhds pos))
  obtain ⟨d,c,big,mul,_,rule⟩ := Full.subprogression h a m modulus
  let b := d*(N+start+1)+c
  have le : N+start+1 ≤ b := by
    have u := Nat.mul_le_mul_right (N+start+1) (show 1 ≤ d from big)
    unfold b
    omega
  refine ⟨b,d,by omega,big,mul,?_⟩
  intro i
  dsimp only
  have e : b+d*i ≡ c [MOD d] := by
    rw [Nat.ModEq,Nat.add_mul_mod_self_left]
    exact Nat.ModEq.modulus_mul_add
  obtain ⟨r,loss⟩ := rule _ e
  refine ⟨r,loss,?_⟩
  have late := after (b+d*i) (by omega)
  have large : 0 < ((b+d*i:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < b+d*i)
  exact (div_lt_iff₀ large).mp late

end Stripes.Density
