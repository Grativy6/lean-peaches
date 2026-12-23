import SeedFork

noncomputable section
namespace Stripes.Seeds
open Polynomial Center Density Frequency Moments

variable {k a d h : ℕ} {P Q : ℤ[X]}

theorem odd_value (live : Q.map red ≠ 0) (degree : (Q.map red).natDegree=2)
    (eq : (Q.map red).coeff 0=0 ↔ (Q.map red).coeff 1=0) :
    ¬(2:ℤ) ∣ Q.eval 1 := by
  have high : (Q.map red).coeff 2 ≠ 0 := by
    have top := leadingCoeff_ne_zero.mpr live
    rw [leadingCoeff,degree] at top
    exact top
  have bit : ∀ x y z : F, z ≠ 0 → (x=0 ↔ y=0) → x+y+z ≠ 0 := by decide +kernel
  have val : (Q.map red).eval (red 1) ≠ 0 := by
    rw [eval_eq_sum_range,degree,map_one]
    simpa [Finset.sum_range_succ] using bit _ _ _ high eq
  rw [eval_map,eval₂_at_apply] at val
  exact mt (red_zero _).mpr val

theorem odd_layer (live : Q.map red ≠ 0) (degree : (Q.map red).natDegree=2)
    (layer : P=C ((2:ℤ)^h)*Q)
    (same : High (atQ P 0) ((h:ℤ)+1) ↔ High (atQ P 1) ((h:ℤ)+1)) :
    ¬(2:ℤ)^(h+1) ∣ P.eval 1 := by
  rw [reduced_coeff layer,reduced_coeff layer] at same
  rw [layer,eval_mul,eval_C,pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^h ≠ 0)]
  exact odd_value live degree same

def HitsUnit (k a d : ℕ) : Prop :=
  ¬(2:ℤ)^(content k a d+1) ∣ (localPoly k a d).eval 1

theorem HitsUnit.pays (hit : HitsUnit k a d) : Pays k a d :=
  fun dv => hit (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) dv)

/-- If the lifted first moment has exactly the same order as the
    constant, or the constant lies one above the quadratic, no
    second digit has to be computed. -/
theorem forced_unit (old : 4 ≤ d) (seed : Seed k a d)
    (force : Exact (moment a k 1) (constantOrder k a-d) ∨
      2*(d:ℤ)+padicValRat 2 (moment a k 2) < constantOrder k a) :
    HitsUnit k a d := by
  obtain ⟨_,_,_,first,_⟩ := turn_data old seed.1 seed.2.2
  obtain ⟨h,s,_,main,_,_,base,part⟩ := first.exact
  rw [seed.2.1] at main
  have value : Exact (w k a:ℚ) (constantOrder k a) := weight (seed_small seed).1
  have common := (read_content old seed).unique main
  have bill := (exact_unscale ((part 2 (by decide) (by decide)).top (coeff_top main))).eq
  obtain ⟨Q,eq,nz,deg⟩ := main
  unfold HitsUnit
  rw [common.1]
  apply odd_layer nz deg eq
  rw [base.next,(part 1 (by decide) (by decide)).next]
  have lin := (pow_cost d 1).high.mul (locate old seed).linear
  refine ⟨fun x => lin.of_le (by have := value.le x;omega),fun y => ?_⟩
  rcases force with exactPrice|extra
  · exact value.high.of_le (by have := (scale_exact (d:=d) exactPrice).le y;omega)
  · exact value.high.of_le (by omega)

end Stripes.Seeds
