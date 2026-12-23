import JointWidth

noncomputable section
namespace Stripes.Stride
open Finset Slide Mass Filter Topology
open scoped Classical

variable {s : Finset ℕ} {b m t : ℕ}

def Stable (s : Finset ℕ) (m t : ℕ) := ∀ b ∈ s, SameLosses (row b m t) b
def pool (s : Finset ℕ) (m : ℕ) := Icc 1 (2^span s m)
def good (s : Finset ℕ) (m : ℕ) := (pool s m).filter (Stable s m)
def invoice (s : Finset ℕ) := ∑ b ∈ s, priceCap b

theorem each_row (check : Test s m) (hb : b ∈ s) :
    (∀ t ≤ 2^span s m, deficit (row b m t)=deficit b+2*added b m t ∧
      added b m t ≤ available b) ∧
    extraPairs b m (span s m)*(m+1) ≤ priceCap b*2^span s m := by
  obtain ⟨small,width⟩ := cut check
  have off := each hb m
  have fit : span s m+Density.bits m+8*reserve b m ≤ m := by omega
  have paired := (bound (depth check hb) small fit).1
  have limit := (whole (depth check hb) small fit).2
  exact ⟨paired,(Nat.mul_le_mul_left _ (show m+1 ≤ 2^Density.bits m from
    Nat.lt_log2_self)).trans limit⟩

theorem stable_iff (check : Test s m) (inside : t ∈ pool s m) :
    Stable s m t ↔ ∀ b ∈ s, added b m t=0 := by
  constructor
  · intro kept b hb
    have eq := same_total (kept _ hb)
    rw [added,eq,Nat.sub_self]
  · intro no b hb
    have eq := ((each_row check hb).1 _ (mem_Icc.mp inside).2).1
    apply same_front check hb
    rw [no _ hb] at eq
    omega

theorem all_pairs (check : Test s m) :
    (∑ b ∈ s, extraPairs b m (span s m))*(m+1) ≤ invoice s*2^span s m := by
  rw [invoice,sum_mul,sum_mul]
  exact sum_le_sum (fun _ hb => (each_row check hb).2)

theorem missed_price (check : Test s m) :
    2^span s m-(good s m).card ≤ ∑ b ∈ s, extraPairs b m (span s m) := by
  have count : (pool s m).card=2^span s m := by rw [pool,Nat.card_Icc,Nat.add_sub_cancel]
  have parts := card_filter_add_card_filter_not (s:=pool s m) (Stable s m)
  rw [count] at parts
  change (good s m).card+_=2^span s m at parts
  rw [← parts,Nat.add_sub_cancel_left,card_filter]
  unfold extraPairs
  rw [sum_comm]
  apply sum_le_sum
  intro t ht
  split
  · rename_i bad
    have some := mt (stable_iff check ht).mpr bad
    push Not at some
    obtain ⟨b,hb,nz⟩ := some
    have paid : added b m t ≤ ∑ b ∈ s, added b m t :=
      single_le_sum (f:=fun b => added b m t) (fun _ _ => Nat.zero_le _) hb
    omega
  · exact Nat.zero_le _

/-- All but at most invoice/(m+1) of the multiplier proportion
    preserve every split at every depth, for the same whole block. -/
theorem exceptional (check : Test s m) :
    (2^span s m-(good s m).card)*(m+1) ≤ invoice s*2^span s m :=
  (Nat.mul_le_mul_right _ (missed_price check)).trans (all_pairs check)

theorem stable_fraction (s : Finset ℕ) :
    Tendsto (fun m : ℕ => ((good s m).card:ℝ)/2^span s m) atTop (𝓝 1) := by
  have right : Tendsto (fun m : ℕ => (invoice s:ℝ)/(m+1:ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have fewer (m : ℕ) : (good s m).card ≤ 2^span s m := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [pool,Nat.card_Icc,Nat.add_sub_cancel]
  have rate : Tendsto (fun m : ℕ => ((2^span s m-(good s m).card:ℕ):ℝ)/2^span s m)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (by intro;positivity)) ?_ right
    filter_upwards [works s] with m test
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast exceptional test
  have endRate : Tendsto (fun m : ℕ => 1-((2^span s m-(good s m).card:ℕ):ℝ)/2^span s m)
      atTop (𝓝 1) := by simpa using rate.const_sub 1
  apply endRate.congr'
  filter_upwards with m
  rw [Nat.cast_sub (fewer m),Nat.cast_pow,Nat.cast_ofNat,sub_div,
    div_self (by positivity : (2:ℝ)^span s m ≠ 0)]
  ring

end Stripes.Stride
