import DeepExamples
import JetProof

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Polynomial Stripes.Tree

variable {k a d c v : ℕ}

/-- The fourth coefficient lies at the boundary 4d = v.
    Read it too, and use the ordinary tail starting at degree five. -/
def five (k a d c v : ℕ) : Bool :=
  let l := (jet k a d 4 c).1
  (List.range 5).all (fun i =>
    (l[i]?.getD 0) % (2:ℤ)^(v+1) == (if i ≤ 2 then (2:ℤ)^v else 0))

theorem five_layer (test : five k a d c v) (cap : v+1 ≤ 5*d) :
    Layer (onDisk a d (segment k c)) v 2 := by
  have digit : Exhibits (onDisk a d (segment k c)) v (1+X+X^2) := by
    apply from_coeff
    intro i
    by_cases small : i < 5
    · simp only [five,List.all_eq_true,List.mem_range,beq_iff_eq] at test
      have check := test i small
      rw [(jet_correct k a d 4 c).1 i (by omega)] at check
      interval_cases i <;> simpa [coeff_one,coeff_X,coeff_X_pow] using check
    have size : (1+X+X^2:ℤ[X]).natDegree < 5 := by
      apply (natDegree_add_le _ _).trans_lt
      simp
    have large : (2:ℤ)^(v+1) ∣ (onDisk a d (segment k c)).coeff i := by
      rw [onDisk_coeff,← pow_mul,mul_comm d]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (cap.trans
        (Nat.mul_le_mul_right _ (by omega : 5 ≤ i)))) _
    rw [Int.emod_eq_zero_of_dvd large,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  have deg : (((1+X+X^2:ℤ[X]).map red)).natDegree=2 := by
    simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X]
    rw [natDegree_add_eq_right_of_natDegree_lt (by simp)]
    simp
  exact deg ▸ from_digit digit (fun bad => by rw [bad,natDegree_zero] at deg;contradiction)

def witness : ℕ := 26589047229808068520014

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem return_check :
    five witness 138 70 143 280 ∧ preserves 75 138 70 143 280 ∧
      observe witness 75 138 71 143 280 0 ∧
      observe witness 75 (138+2^70) 71 143 280 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem return_loss (rem : k%2^75=witness) :
    loss (Window.Settling.cleared k) 138 70=2 := by
  obtain ⟨pass,safe,low,high⟩ := return_check
  have dv : 2^75 ∣ 2^75*(k/2^75) := dvd_mul_right _ _
  obtain ⟨ready,deg⟩ := transfer dv (five_layer pass (by decide)) safe
  rw [show 2^75*(k/2^75)+witness=k by rw [← rem,Nat.div_add_mod]] at ready deg
  obtain ⟨left,l⟩ := Stripes.observed low rem
  obtain ⟨right,r⟩ := Stripes.observed high rem
  rw [cleared_loss,exact_loss (by decide : 138 < 2^70) ready left right,loss,deg]
  rw [show 70+1=71 by rfl,l,r]

end Stripes.Deep
