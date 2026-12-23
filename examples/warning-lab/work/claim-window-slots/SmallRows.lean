import Coefficients

noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Window.K Window.Difference Window.Warning

def samples (k : ℕ) := (k.log2+3)*k
def price (k : ℕ) := 3*samples k+4
def depth (k : ℕ) := price k*(2*k)

def Small (k : ℕ) (P : ℤ[X]) := ∀ i : ℕ, i≤2*k →
  (P.eval (i:ℤ)).natAbs ≤ 2^(2*samples k)

theorem sample_eq (k : ℕ) : samples k = k+cost k := by
  unfold samples cost
  ring

theorem eval_bound {P : ℤ[X]} {k L : ℕ} (b : Box P k (2^L)) (i : ℕ) (le : i≤2*k) :
    (P.eval (i:ℤ)).natAbs ≤ 2^(L+samples k) := by
  by_cases z : i=0
  · rw [z,Nat.cast_zero,←coeff_zero_eq_eval_zero]
    exact (b.bound 0).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have lim : i≤2^(k.log2+2) := by
    rw [pow_succ']
    exact le.trans (Nat.mul_le_mul_left _ Nat.lt_log2_self.le)
  apply (b.at_integer i (Nat.pos_of_ne_zero z)).trans
  calc
    _ ≤ 2^k * (2^L * (2^(k.log2+2))^k) := by gcongr
    _ = _ := by rw [←pow_mul,←pow_add,←pow_add];congr 1;unfold samples;ring

theorem sample_cleared (k : ℕ) : Small k (cleared k) := by
  have h := height k
  rw [(cleared_degree k).2] at h
  intro i le
  exact (eval_bound h i le).trans (Nat.pow_le_pow_right (by decide) (by rw [sample_eq];omega))

theorem sample_derivative (k : ℕ) : Small k (cleared k).derivative := by
  have h := (height k).hasse 1
  rw [hasseDeriv_one',(cleared_degree k).2,←pow_add,←sample_eq] at h
  intro i le
  rw [two_mul]
  exact eval_bound h i le

theorem nonzero_row (k i : ℕ) : (cleared k).eval (i:ℤ) ≠ 0 := by
  rw [cleared_at]
  have h := positive i k
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k) (by positivity)

theorem factor_value {F P : ℤ[X]} (d : P ∣ F) (x : ℤ) : P.eval x ∣ F.eval x := by
  obtain ⟨Q,e⟩ := d
  rw [e,eval_mul]
  exact dvd_mul_right _ _

theorem sample_factor {k : ℕ} {P : ℤ[X]} (d : P ∣ cleared k) : Small k P :=
  fun i le => (Int.natAbs_le_of_dvd_ne_zero (factor_value d _) (nonzero_row k i)).trans
    (sample_cleared k i le)

theorem factorial_height (k : ℕ) : k.factorial ≤ 2^samples k := by
  rw [samples,pow_mul]
  exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left
    (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))) _)

theorem diff_dvd (P : ℤ[X]) (r x : ℤ) : x-r ∣ P.eval x-P.eval r := by
  have d := dvd_trans (dvd_pow_self (x-r) (by decide : 2≠0)) (remainder P r x)
  exact (dvd_sub_left (dvd_mul_right _ _)).mp d

-- Small values at all early rows stop an integer polynomial taking
-- another small value very far away. No bound on factor coefficients.
theorem far_larger {k x h : ℕ} {P : ℤ[X]} (pos : 0<P.natDegree) (deg : P.natDegree≤k)
    (hk : k≤2^h) (past : 2^(h+2) ≤ x)
    (small : ∀ i : ℕ, i≤k → (P.eval (i:ℤ)).natAbs≤2^h) :
    2^h < (P.eval (x:ℤ)).natAbs := by
  by_contra! low
  let Q := P-C (P.eval (x:ℤ))
  have no : Q=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (f:=fun i : Fin (k+1) => (i.val:ℤ)) (by intro i j e;exact Fin.ext (Int.ofNat_inj.mp e))
    · intro i
      rw [show Q=P-C (P.eval (x:ℤ)) from rfl,eval_sub,eval_C,sub_eq_zero]
      by_contra ne
      have bill := Int.natAbs_le_of_dvd_ne_zero (diff_dvd P (i.val:ℤ) (x:ℤ))
        (sub_ne_zero.mpr (Ne.symm ne))
      have top := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add low (small i.val (by omega)))
      rw [pow_add] at past
      omega
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans
        (max_le deg (by rw [natDegree_C];omega))) (Nat.lt_succ_self _)
  have e := sub_eq_zero.mp no
  rw [e,natDegree_C] at pos
  contradiction

end Window.Slots
