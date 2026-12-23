import StrideBudget

noncomputable section
namespace Stripes.Stride
open Finset Slide Mass Filter Topology

variable {b m L w j : ℕ}

def extraPairs (b m L : ℕ) := ∑ t ∈ Icc 1 (2^L), added b m t

theorem window_sum (room : reserve b m ^2 < m) (small : w ≤ L)
    (fit : L+w+8*reserve b m ≤ m) (c : ℕ) (top : c+2^(w+j) ≤ 2^L) :
    (∑ t ∈ Ioc c (c+2^(w+j)), added b m t) ≤ 2^j*priceCap b := by
  induction j generalizing c with
  | zero =>
    rw [pow_zero,one_mul]
    apply (bound room small fit).2
    · exact fun _ mem => (mem_Ioc.mp mem).2.trans top
    · intro x hx y hy
      obtain ⟨lx,rx⟩ := mem_Ioc.mp hx
      obtain ⟨ly,ry⟩ := mem_Ioc.mp hy
      rw [Nat.add_zero] at rx ry
      omega
  | succ j ih =>
    have twice : 2^(w+(j+1))=2^(w+j)+2^(w+j) := by
      rw [← Nat.add_assoc,pow_succ,mul_two]
    rw [twice] at top
    rw [twice,← add_assoc,← sum_Ioc_consecutive _ (Nat.le_add_right c (2^(w+j)))
      (Nat.le_add_right _ (2^(w+j))),pow_succ,mul_two,add_mul]
    have first : c+2^(w+j) ≤ 2^L := (Nat.add_le_add_left
      (Nat.le_add_right _ (2^(w+j))) c).trans top
    exact Nat.add_le_add (ih c first) (ih (c+2^(w+j)) (by rwa [add_assoc]))

/-- The total number of exceptional multipliers and all the extra
    pairs they lose have the same bound on this larger range. -/
theorem whole (room : reserve b m ^2 < m) (small : w ≤ L)
    (fit : L+w+8*reserve b m ≤ m) :
    (failures b m L).card ≤ extraPairs b m L ∧
      extraPairs b m L*2^w ≤ priceCap b*2^L := by
  constructor
  · rw [failures,card_filter,extraPairs]
    apply sum_le_sum
    intro t ht
    have eq := ((bound room small fit).1 _ (mem_Icc.mp ht).2).1
    split <;> omega
  · have hv : w+(L-w)=L := Nat.add_sub_of_le small
    have straight := window_sum (j:=L-w) room small fit 0 (by rw [zero_add,hv])
    rw [zero_add,hv,← Icc_add_one_left_eq_Ioc,zero_add] at straight
    apply (Nat.mul_le_mul_right _ straight).trans
    rw [mul_comm _ (priceCap b),mul_assoc,Nat.pow_sub_mul_pow _ small]

theorem initial_interval (room : reserve b m ^2 < m) (fit : 2*L+8*reserve b m ≤ m) :
    (failures b m L).card ≤ extraPairs b m L ∧ extraPairs b m L ≤ priceCap b := by
  obtain ⟨first,last⟩ := whole room le_rfl (by omega : L+L+8*reserve b m ≤ m)
  exact ⟨first,Nat.le_of_mul_le_mul_right last (Nat.two_pow_pos _)⟩

theorem proportion (room : reserve b m ^2 < m) (small : w ≤ L)
    (fit : L+w+8*reserve b m ≤ m) :
    (extraPairs b m L:ℝ)/2^L ≤ (priceCap b:ℝ)/2^w := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (whole room small fit).2

/-- Number of free high digits when the subinterval length is
    2^bits(m), just beyond m. -/
def broad (b m : ℕ) := m-(8*reserve b m+Density.bits m)

theorem broad_fit (room : reserve b m ^2 < m) :
    Density.bits m ≤ broad b m ∧ broad b m+Density.bits m+8*reserve b m=m := by
  have cost : Density.bits m ≤ reserve b m := by
    have := Nat.mul_le_mul_right (Slide.gap b m) (show 1 ≤ b+3 by omega)
    unfold reserve
    have lt : Density.bits m ≤ Slide.gap b m := Nat.le_add_left _ _
    omega
  have high : 100 ≤ reserve b m := by unfold reserve fee;omega
  have large : 100*reserve b m ≤ m := by nlinarith
  unfold broad
  omega

theorem mean_small (room : reserve b m ^2 < m) :
    (extraPairs b m (broad b m):ℝ)/2^broad b m ≤ (priceCap b:ℝ)/(m+1:ℕ) := by
  obtain ⟨small,eq⟩ := broad_fit room
  apply (proportion room small eq.le).trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast (show m+1 ≤ 2^Density.bits m from Nat.lt_log2_self))

theorem mean_zero (b : ℕ) :
    Tendsto (fun m : ℕ => (extraPairs b m (broad b m):ℝ)/2^broad b m) atTop (𝓝 0) := by
  have right : Tendsto (fun m : ℕ => (priceCap b:ℝ)/(m+1:ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact squeeze_zero' (Eventually.of_forall (by intro;positivity))
    ((eventually_room b).mono (fun _ => mean_small)) right

end Stripes.Stride
