import SameLosses

noncomputable section
namespace Stripes.Mass
open Finset Slide Density Filter Topology

variable {b m i n : ℕ}

/-- Absolute error includes early copies that could lose fewer places. -/
def error (b i : ℕ) := (deficit (b+2^i) - deficit b) + (deficit b - deficit (b+2^i))
def cumulative (b n : ℕ) := ∑ i ∈ range n, error b i
def bound (b : ℕ) := 2*((3*b-1)*available b)

theorem interval_error (paid :
    (∀ t ≤ 2^(m/3), deficit (row b m t)=deficit b+2*added b m t ∧
      added b m t ≤ available b) ∧
    (∑ t ∈ Icc 1 (2^(m/3)), added b m t) ≤ (3*b-1)*available b)
    (room : n ≤ m/3+1) :
    cumulative b (m+n) ≤ cumulative b m+bound b := by
  let f := fun j : ℕ => 2^(j-m)
  let S := Ico m (m+n)
  have fit (j : ℕ) (mem : j ∈ S) : f j ≤ 2^(m/3) := by
    obtain ⟨_,cap⟩ := mem_Ico.mp mem
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have inj : Set.InjOn f S := by
    intro x hx y hy eq
    have l := (mem_Ico.mp hx).1
    have r := (mem_Ico.mp hy).1
    have := Nat.pow_right_injective (a:=2) le_rfl eq
    omega
  have sub : S.image f ⊆ Icc 1 (2^(m/3)) := by
    intro t mem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    exact mem_Icc.mpr ⟨Nat.two_pow_pos _,fit _ hj⟩
  have one (j : ℕ) (mem : j ∈ S) : error b j=2*added b m (f j) := by
    have same := (paid.1 _ (fit _ mem)).1
    have eq : row b m (f j)=b+2^j := by
      rw [row,show f j=2^(j-m) from rfl,← pow_add,Nat.add_sub_of_le (mem_Ico.mp mem).1]
    rw [eq] at same
    unfold error
    omega
  rw [cumulative,← sum_range_add_sum_Ico _ (Nat.le_add_right m n),cumulative,
    sum_congr (s₁:=S) rfl one,← mul_sum,← sum_image inj]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2
    ((sum_le_sum_of_subset sub).trans paid.2))

theorem local_error (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m/3+1,
      cumulative b (m+n) ≤ cumulative b m+bound b := by
  filter_upwards [total b] with m paid n room
  exact interval_error paid room

theorem error_log (b : ℕ) :
    ∃ C, ∀ N, cumulative b N ≤ C+bits N*(3*bound b) := by
  obtain ⟨a,late⟩ := eventually_atTop.mp (local_error b)
  let d := a+1
  let C := cumulative b (3*d)
  have loop (j : ℕ) :
      cumulative b (3*(2^j*d)) ≤ C+j*(3*bound b) := by
    induction j with
    | zero => simp [C]
    | succ j ih =>
      let m := 2^j*d
      have ge : a < m := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left d (Nat.two_pow_pos _))
      have A := late (3*m) (by omega) m (by omega)
      have B := late (3*m+m) (by omega) m (by omega)
      have D := late (3*m+m+m) (by omega) m (by omega)
      rw [pow_succ',mul_assoc 2 (2^j),Nat.succ_mul j,show 3*(2*(2^j*d))=3*m+m+m+m by
        unfold m;omega]
      change cumulative b (3*m) ≤ _ at ih
      omega
  refine ⟨C,fun N => le_trans ?_ (loop (bits N))⟩
  have pos := Nat.le_mul_of_pos_right (2^bits N) (show 0 < d by unfold d;omega)
  have large : N < 2^bits N := Nat.lt_log2_self
  exact sum_le_sum_of_subset (range_mono (by omega))

theorem mean_error (b : ℕ) :
    Tendsto (fun N : ℕ => (cumulative b N:ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨C,ord⟩ := error_log b
  have right : Tendsto (fun N : ℕ => (C:ℝ)/N+((bits N:ℝ)/N)*(3*(bound b:ℝ)))
      atTop (𝓝 0) := by
    have first : Tendsto (fun N : ℕ => (C:ℝ)/N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using first.add ((power_over_input 1).mul_const (3*(bound b:ℝ)))
  apply squeeze_zero (fun N => by positivity) _ right
  intro N
  rw [div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ord N) (by positivity)

end Stripes.Mass
