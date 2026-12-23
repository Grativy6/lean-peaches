import SliverCount

noncomputable section
namespace Stripes.Expansion
open Finset Filter Topology
open scoped Classical

variable {m q : ℕ}

def band (m : ℕ) := Nat.clog 2 (2*m.log2)
def successful (m : ℕ) := (Icc 1 (extent m (band m))).filter (Full m)

theorem enough (late : 28 ≤ m) :
    2 ≤ band m ∧ band m ≤ m.log2 ∧
    2*m.log2 ≤ 2^(band m) ∧ 2^(band m) < 4*m.log2 := by
  have min := (covers late).1
  have lo : 2*m.log2 ≤ 2^(band m) := Nat.le_pow_clog (by decide) _
  have bottom : 2 ≤ band m := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : band m ≤ 1)
    omega
  have before : 2^(band m).pred < 2*m.log2 :=
    Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2*m.log2)
  have step : 2^(band m) = 2^(band m).pred*2 := by
    rw [← pow_succ,show (band m).pred+1=band m from Nat.succ_pred_eq_of_pos (by omega)]
  exact ⟨bottom,Nat.clog_le_of_le_pow (Nat.mul_le_pow (by decide : 2 ≠ 1) _),lo,by omega⟩

theorem wide (late : 28 ≤ m) :
    2^m < extent m (band m)*(2*m.log2) ∧
    extent m (band m)*m.log2 ≤ 2^m := by
  obtain ⟨lo,hi,left,right⟩ := enough late
  have bound := (covers late).2
  have eq : extent m (band m)*2^(band m)=2^m*2 := by
    rw [extent,← pow_add,show m-band m+1+band m=m+1 by omega,pow_succ]
  have big := Nat.mul_lt_mul_of_pos_left right (show 0 < extent m (band m) from Nat.two_pow_pos _)
  have small := Nat.mul_le_mul_left (extent m (band m)) left
  rw [eq,← mul_assoc,mul_comm _ 4,mul_assoc] at big
  rw [eq,← mul_assoc,mul_comm _ 2,mul_assoc] at small
  rw [← mul_assoc,mul_comm _ 2,mul_assoc]
  omega

theorem scaling (late : 28 ≤ m) :
    fringe m (band m)*m ≤ 8*length m := by
  obtain ⟨lo,hi,big,_⟩ := enough late
  have le : 2^band m ≤ m := (Nat.pow_le_pow_right (by decide) hi).trans
    (Nat.log2_self_le (by omega))
  have cap := (covers late).2
  apply (Nat.mul_le_mul_left _ (Nat.lt_log2_self (n:=m)).le).trans
  rw [fringe,length,← pow_add,show (8:ℕ)=2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The possible exceptions have proportion at most 8/m.
    The loss count includes a multiplier only once, even if both fail. -/
theorem exceptions (late : 28 ≤ m) :
    (losses m (band m)).card*m ≤ 8*extent m (band m) := by
  obtain ⟨lo,hi,big,_⟩ := enough late
  have low := (covers late).1
  have short := (sliver late lo hi (by omega)).trans
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  apply (Nat.mul_le_mul_right m short).trans
  rw [block_size hi,mul_assoc,mul_left_comm 8]
  exact Nat.mul_le_mul_left _ (scaling late)

theorem pointwise (late : 28 ≤ m) :
    ((losses m (band m)).card:ℝ)/extent m (band m) ≤ 8/(m:ℝ) := by
  have size : 0 < extent m (band m) := Nat.two_pow_pos _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast exceptions late

theorem fraction :
    Tendsto (fun m : ℕ => ((successful m).card:ℝ)/extent m (band m)) atTop (𝓝 1) := by
  have failures : Tendsto (fun m : ℕ => ((losses m (band m)).card:ℝ)/extent m (band m))
      atTop (𝓝 0) := by
    have high : Tendsto (fun m : ℕ => (8:ℝ)/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact squeeze_zero' (Eventually.of_forall (by intro;positivity))
      ((eventually_ge_atTop 28).mono (fun _ h => pointwise h)) high
  have last : Tendsto (fun m : ℕ => 1-((losses m (band m)).card:ℝ)/extent m (band m))
      atTop (𝓝 1) := by simpa using failures.const_sub 1
  apply last.congr'
  filter_upwards with m
  have count : (successful m).card+(losses m (band m)).card=extent m (band m) := by
    rw [successful,losses,card_filter_add_card_filter_not,Nat.card_Icc,Nat.add_sub_cancel]
  have size : 0 < extent m (band m) := Nat.two_pow_pos _
  have eq : (1:ℝ)=extent m (band m)/(extent m (band m):ℝ) :=
    (div_self (by positivity : (extent m (band m):ℝ) ≠ 0)).symm
  rw [eq,← sub_div,sub_eq_iff_eq_add.mpr (by exact_mod_cast count.symm :
    (extent m (band m):ℝ)=(successful m).card+((losses m (band m)).card:ℝ))]

end Stripes.Expansion
