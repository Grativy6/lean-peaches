import Bill
noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Window.Difference

-- A uniform height bound for every stage of the two recurrences.
theorem stages (p : ℕ) (k : ℕ) (le : k≤2^p) :
    Box (falling k) k (2^(p*k)) ∧ Box (cleared k) k (2^((p+1)*k)) := by
  induction k with
  | zero =>
    have b : Box (1:ℤ[X]) 0 1 := by
      refine ⟨by simp,fun i => ?_⟩
      rw [coeff_one]
      split <;> simp
    simpa [falling,cleared] using b
  | succ k ih =>
    obtain ⟨f,c⟩ := ih (by omega)
    have a : Box (falling (k+1)) (k+1) (2^(p*(k+1))) := by
      rw [falling,sub_mul,mul_comm X]
      have g := f.shift 1
      rw [pow_one] at g
      apply (g.sub ((f.scale (k:ℤ)).widen (Nat.le_succ _) le_rfl)).widen le_rfl
      rw [Int.natAbs_natCast,Nat.mul_succ,pow_add,Nat.add_comm _ (k*_),
        ←Nat.succ_mul,Nat.mul_comm (2^(p*k))]
      exact Nat.mul_le_mul_right _ le
    refine ⟨a,?_⟩
    rw [cleared]
    apply (((c.scale ((k:ℤ)+1)).widen (Nat.le_succ _) le_rfl).add a).widen le_rfl
    have u : ((k:ℤ)+1).natAbs=k+1 := by omega
    rw [u,Nat.mul_succ (p+1),pow_add,pow_succ' 2 p,Nat.mul_comm (2^((p+1)*k)),
      Nat.mul_assoc 2,two_mul]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ le)
    rw [Nat.mul_succ,Nat.add_comm (p*k),pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem height (k : ℕ) : Box (cleared k) (cleared k).natDegree (2^cost k) := by
  rw [(cleared_degree _).2,cost,Nat.mul_comm k]
  exact (stages (k.log2+1) k Nat.lt_log2_self.le).2

def allowance (k : ℕ) :=
  (16*k+1)*((cost k+2)*(16*k+2)+2)+1

-- Make the existential constant in the earlier box argument explicit.
theorem make (k t : ℕ) (pk : 0<k) (pt : 0<t) :
    ∃ A B : ℤ[X], Box A ((16*k+1)*t) (2^(allowance k*t)) ∧
      Box B ((16*k+1)*t) (2^(allowance k*t)) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared k) (32*t) A B := by
  obtain ⟨mon,deg⟩ := cleared_degree k
  obtain ⟨A,B,sa,sb,ne,diag⟩ := collision mon deg pk (height k) rfl (spare_room k _ t pt)
  let K := (16*k+1)*((cost k+2)*(16*k+2)+2)
  have pay : 2^(K*t+1) ≤ 2^(allowance k*t) := Nat.pow_le_pow_right (by decide) (by
    change K*t+1≤(K+1)*t
    rw [Nat.add_mul,one_mul]
    omega)
  exact ⟨A,B,sa.widen le_rfl pay,sb.widen le_rfl pay,ne,diag⟩

end Window.Slots
