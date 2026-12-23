import SlideBudget

noncomputable section
namespace Stripes.Slide
open Phase Frequency Filter Topology

def extra (b : ℕ) := 50+2*(tests b+5)
def gap (b m : ℕ) := extra b+Density.bits m
def fee (b : ℕ) :=
  100+(b+1).factorial+(b+1)*horizon b+(slopeOrder b).natAbs+b+1
def reserve (b m : ℕ) := fee b+(b+3)*gap b m

variable {b m l : ℕ}

theorem address_room (b m l : ℕ) (low : 3*l ≤ m) (pos : 1 ≤ m) :
    2*((tests b+2)*m+(m+l+1)) < 2^(gap b m) := by
  have first : 2*(tests b+5) < 2^(extra b) :=
    lt_of_le_of_lt (by unfold extra;omega) (Nat.lt_two_pow_self (n:=extra b))
  have second : m < 2^Density.bits m := Nat.lt_log2_self
  rw [gap,pow_add]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_lt_of_le first second.le (Nat.two_pow_pos _))
  nlinarith

theorem range_test (room : reserve b m ^2 < m) (low : 3*l ≤ m) :
    (failures b m l).card ≤ allowance b := by
  let g := gap b m
  let e := reserve b m
  let n := tests b
  let R := m+l+1
  let H := (n+2)*m
  let c := (b+1).factorial
  let D := horizon b+c+(b+1)*g
  have length : 50 ≤ g := by unfold g gap extra;omega
  have cap : (b+3)*g=b*g+3*g := by ring
  have fees : e=100+c+(b+1)*horizon b+(slopeOrder b).natAbs+b+1+(b+3)*g := rfl
  have lt : 100 ≤ e := by omega
  have upper : e^2 < m := room
  have price : 100*e ≤ m := by nlinarith
  have mult : (b+1)*g=b*g+g := by ring
  have width : D ≤ e := by
    have := Nat.mul_le_mul_right (horizon b) (show 1 ≤ b+1 by omega)
    unfold D
    omega
  have sizes : Sizes b m l R H (H+R) e (m-(l+3*e)) n g (b+1+g*b) := by
    refine ⟨low,rfl,rfl,rfl,by omega,rfl,address_room _ _ _ low (by omega),rfl,?_,?_,
      ?_,lt,price⟩
    · rw [mul_comm g b];omega
    · omega
    · omega
  obtain ⟨small,rules⟩ := automatic_scale b g c length Nat.lt_two_pow_self m
    (lt_of_le_of_lt (Nat.pow_le_pow_left width 2) upper)
  exact direct_bound sizes rules small rfl

theorem reserve_bound (b m : ℕ) :
    reserve b m ≤ (fee b+(b+3)*(extra b+1))*Density.bits m := by
  have bits : 1 ≤ Density.bits m := Nat.succ_pos _
  have first := Nat.mul_le_mul_left (fee b) bits
  have second := Nat.mul_le_mul_left (extra b) bits
  have bound : gap b m ≤ (extra b+1)*Density.bits m := by
    rw [gap,add_mul,one_mul]
    rw [mul_one] at second
    omega
  rw [reserve,add_mul (fee b),mul_assoc (b+3)]
  exact Nat.add_le_add (by simpa only [mul_one] using first) (Nat.mul_le_mul_left _ bound)

theorem eventually_room (b : ℕ) : ∀ᶠ m : ℕ in atTop, reserve b m ^2 < m := by
  let K := fee b+(b+3)*(extra b+1)
  have bound : Tendsto (fun m : ℕ => (K:ℝ)^2*((Density.bits m:ℝ)^2/m)) atTop (𝓝 0) := by
    simpa using (Density.power_over_input 2).const_mul ((K:ℝ)^2)
  filter_upwards [eventually_gt_atTop (0:ℕ),bound.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1))] with m pos good
  have step : (K:ℝ)^2*((Density.bits m:ℝ)^2/m) < 1 := good
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (m:ℝ)),one_mul,← mul_pow] at step
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (reserve_bound b m) 2)
  exact_mod_cast step

/-- At most b(3b-1) multipliers can change the exact deficit,
    among all positive t up through 2^(m/3), once m is large enough.
    In particular the cap is zero at the base allowance zero. -/
theorem sparse (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, (failures b m (m/3)).card ≤ (3*b-1)*b := by
  filter_upwards [eventually_room b] with m large
  have val := range_test (l:=m/3) large (by omega)
  by_cases h : b=0
  · simpa [h,allowance] using val
  simpa only [allowance,tests,max_eq_right (by omega : 2 ≤ 3*b)] using val

end Stripes.Slide
