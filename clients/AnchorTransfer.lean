import clients.PrefixRigidity

/-! # Paying for a move from the occupied anchor

Moving a fraction of the existing anchor slope one label farther attains the
global reading-price bound at the first free address. Reversing the move has
the same reading displacement and a different amplitude cost. -/

namespace CleanPeaches.AnchorTransfer
open Finset ResidueRow MovingPair PrefixRigidity

def moved (H : ℕ) (a : ℚ) := (base H).addScaled (invisiblePair H) a

theorem fits (H : ℕ) (a : ℚ) : (moved H a).FitsThrough H := by
  intro k hk limit
  rw [moved,value_addScaled,invisiblePair_on_prefix limit,mul_zero,add_zero]
  exact base_fit H k hk limit

private theorem at_coeff (r s : ResidueRow) (a : ℚ) (d : ℕ) :
    (r.addScaled s a).coeff d = r.coeff d + a*s.coeff d := by
  by_cases h : d ∈ r.support ∪ s.support
  · change (if _ : d ∈ r.support ∪ s.support then r.coeff d+a*s.coeff d else 0) = _
    rw [dite_eq_left h]
  · have hr : d ∉ r.support := fun hd ↦ h (mem_union_left _ hd)
    have hs : d ∉ s.support := fun hd ↦ h (mem_union_right _ hd)
    simp [coeff,addScaled,h,hr,hs]

private theorem anchor (H : ℕ) (hH : 0 < H) :
    (base H).coeff (H+1) = ((H+1 : ℕ) : ℚ)*FirstPower.moebiusSlope H := by
  simp [coeff,base,FirstPower.balancedPrefix,hH.ne']

private theorem far_labels (H : ℕ) (a : ℚ) : extras (moved H a) H = {H+2} := by
  ext d
  change ((d ∈ (Icc 1 (H+1) ∪ {H+1,H+2} : Finset ℕ).filter (H+1 < ·)) ↔ d ∈ ({H+2} : Finset ℕ))
  simp only [mem_filter,mem_union,mem_Icc,mem_insert,mem_singleton]
  omega

/-- Exact signed amplitude change, including cancellation against the old anchor. -/
theorem amplitude_change {H : ℕ} (hH : 0 < H) (a : ℚ) :
    (moved H a).amplitude-(base H).amplitude =
      ((H : ℚ)+1)*(|FirstPower.moebiusSlope H+a| - |FirstPower.moebiusSlope H|) + (H+2)*|a| := by
  have tailzero : (base H).coeff (H+2) = 0 := by
    have nh : H+2 ∉ (base H).support := by change H+2 ∉ Icc 1 (H+1); simp
    simp [coeff,nh]
  have zero : (base H).coeff 1 = 0 := by simp [coeff,base,FirstPower.balancedPrefix]
  have p0 : (invisiblePair H).coeff 1 = 0 := by
    have out : 1 ∉ (invisiblePair H).support := by
      change 1 ∉ ({H+1,H+2} : Finset ℕ); simp [hH.ne']
    simp [coeff,out]
  have p1 : (invisiblePair H).coeff (H+1) = ((H+1 : ℕ):ℚ) := by simp [coeff,invisiblePair]
  have p2 : (invisiblePair H).coeff (H+2) = -((H+2 : ℕ):ℚ) := by simp [coeff,invisiblePair]
  rw [amplitude_difference hH (fits H a),far_labels,sum_singleton]
  simp only [moved,at_coeff,p0,p1,p2,zero,tailzero,anchor H hH,zero_add,add_zero,mul_zero,abs_zero]
  rw [show ((H+1 : ℕ):ℚ)*FirstPower.moebiusSlope H+a*((H+1 : ℕ):ℚ) =
      ((H+1 : ℕ):ℚ)*(FirstPower.moebiusSlope H+a) by ring]
  simp only [abs_mul,abs_neg]
  push_cast
  simp only [abs_of_nonneg (by positivity : 0 ≤ (H:ℚ)+1),abs_of_nonneg (by positivity : 0 ≤ (H:ℚ)+2)]
  ring

theorem first_reading (H : ℕ) (a : ℚ) : (moved H a).value (H+1)-(base H).value (H+1) =
    -((H+1 : ℕ):ℚ)*a := by
  rw [moved,value_addScaled,invisiblePair_at_next]; ring

/-- Moving a fraction of the original signed slope towards the next label uses
the cheapest possible amplitude per unit of reading. The reverse direction costs
2H+3 times as much for exactly the same absolute displacement. -/
theorem both_ways {H : ℕ} (hH : 0 < H) {t : ℚ} (nonneg : 0 ≤ t) (unit : t ≤ 1) :
    let a := t*FirstPower.moebiusSlope H
    (moved H (-a)).amplitude-(base H).amplitude = |a| ∧
    (moved H a).amplitude-(base H).amplitude = (2*(H : ℚ)+3)*|a| ∧
    |(moved H (-a)).value (H+1)-(base H).value (H+1)| = ((H : ℚ)+1)*|a| ∧
    |(moved H a).value (H+1)-(base H).value (H+1)| = ((H : ℚ)+1)*|a| := by
  let S := FirstPower.moebiusSlope H
  dsimp only
  rw [amplitude_change hH,amplitude_change hH,first_reading,first_reading]
  change ((H : ℚ)+1)*(|S + -(t*S)| - |S|) + (H+2)*|-(t*S)| = |t*S| ∧ _
  rw [show S + -(t*S) = (1-t)*S by ring,show S+t*S=(1+t)*S by ring]
  simp only [abs_mul,abs_neg,abs_of_nonneg nonneg,abs_of_nonneg (sub_nonneg.mpr unit),
    abs_of_nonneg (by linarith : (0:ℚ) ≤ 1+t),Nat.cast_add_one]
  rw [abs_of_nonneg (by positivity : 0 ≤ (H:ℚ)+1)]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- No other exact-prefix row with this much extra amplitude can move even one
reading further than the funded turn moves the first free reading. -/
theorem optimal_funded {H : ℕ} (hH : 0 < H) {t : ℚ} (lo : 0 ≤ t) (hi : t ≤ 1)
    {r : ResidueRow} (fit : r.FitsThrough H)
    (affordable : r.amplitude ≤ (moved H (-(t*FirstPower.moebiusSlope H))).amplitude) (k : ℕ) :
    |r.value k-(base H).value k| ≤
      |(moved H (-(t*FirstPower.moebiusSlope H))).value (H+1)-(base H).value (H+1)| := by
  obtain ⟨price,_,reach,_⟩ := both_ways hH lo hi
  rw [reach]
  have cost : r.amplitude-(base H).amplitude ≤ |t*FirstPower.moebiusSlope H| := by linarith only [affordable,price]
  have bound := reading_price hH fit k
  rw [Nat.cast_add_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left cost (by positivity))

end CleanPeaches.AnchorTransfer
