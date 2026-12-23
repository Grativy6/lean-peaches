import RepeatRate

noncomputable section
namespace Stripes.Slide
open Window.Roots Finset Filter Topology
open scoped Classical

variable {s : Finset ℕ} {N a m : ℕ}

theorem keeps_full {b x : ℕ} (ok : Repeats s x) (mem : b ∈ s)
    (full : (places b).card=b) : (places (b+x)).card=b+x := by
  have same := ok _ mem
  rw [deficit,deficit,full,Nat.sub_self] at same
  exact le_antisymm (Density.root_cap _) (Nat.sub_eq_zero_iff_le.mp same)

theorem arithmetic (s : Finset ℕ) (M : ℕ) (pos : 0 < M) (start : ℕ) :
    ∃ x > start, M ∣ x ∧ Repeats s x := by
  obtain ⟨m,late,small,big⟩ := ((multiplier_law s).and
    ((eventually_gt_atTop start).and (eventually_ge_atTop (3*(M*(cost s+1)))))).exists
  let u := (Icc 1 (cost s+1)).image (fun t => M*t)
  have lots : (changes s m).card < u.card := by
    have inj : Function.Injective (fun t : ℕ => M*t) := fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h
    rw [show u.card=cost s+1 by
      unfold u
      rw [card_image_of_injective _ inj,Nat.card_Icc];omega]
    exact Nat.lt_succ_of_le late
  obtain ⟨y,mem,good⟩ := exists_mem_notMem_of_card_lt_card lots
  obtain ⟨t,ht,rfl⟩ := mem_image.mp mem
  obtain ⟨a,b⟩ := mem_Icc.mp ht
  have nonzero : 0 < M*t := Nat.mul_pos pos a
  have lo := Nat.le_mul_of_pos_right (2^m) nonzero
  have hi : M*t ≤ 2^(m/3) :=
    (Nat.mul_le_mul_left M b).trans ((show M*(cost s+1) ≤ m/3 by omega).trans Nat.lt_two_pow_self.le)
  exact ⟨_,small.trans_le (Nat.lt_two_pow_self.le.trans lo),
    dvd_mul_of_dvd_right (dvd_mul_right M t) _,(copied nonzero hi).mp good⟩

/-- A finite computation of the 44 initial counts remains an explicit
    premise. The general recurrence uses no such premise. -/
def fullBlock (a : ℕ) :=
  ∀ j < 44, (places (a+j)).card = a+j

def goodExponents (a N : ℕ) :=
  (range N).filter fun m => fullBlock (a+2^m)

theorem repeat_full (h : fullBlock a) (ok : Repeats (Ico a (a+44)) (2^m)) :
    fullBlock (a+2^m) := by
  intro j low
  rw [add_right_comm a (2^m) j]
  exact keeps_full ok (mem_Ico.mpr (by omega)) (h j low)

theorem full_density (h : fullBlock a) :
    Tendsto (fun N : ℕ => ((goodExponents a N).card:ℝ)/N) atTop (𝓝 1) := by
  have right : Tendsto (fun N : ℕ => (N:ℝ)/N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
    exact (div_self (by positivity : (N:ℝ) ≠ 0)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (density_one (Ico a (a+44))) right ?_ ?_
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨lt,ok⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨lt,repeat_full h ok⟩
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem at_6063 (h : fullBlock 6063) :
    Tendsto (fun N : ℕ => ((goodExponents 6063 N).card:ℝ)/N) atTop (𝓝 1) :=
  full_density h

end Stripes.Slide
