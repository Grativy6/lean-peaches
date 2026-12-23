import ThreeWidths
noncomputable section
namespace Window.Derivative
open Window.Missing Window.Roots Finset

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem fee_iff {k u : ℕ} :
    fee k=u ↔ 2^u∣k.factorial ∧ ¬2^(u+1)∣k.factorial := by
  unfold fee
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)]
  omega

theorem fee14 : fee 14=11 := fee_iff.mpr (by decide +kernel)

theorem surveyed14 : Surveyed 14 3 5 12 seeds14 := by
  refine ⟨by decide,by decide,verified14,?_,at14_long (by decide) 0,
    (sees14 _).mpr (by decide),?_⟩
  · intro x h
    exact of_decide_eq_true (List.all_eq_true.mp
      (show seeds14.all (fun a => decide (a.2≤12))=true by decide +kernel) x h)
  · rw [(roots14 (le_refl 5)).2]
    decide +kernel

theorem peak14 : peak 14=12 := by
  rw [surveyed14.maximum]
  unfold costOf
  rw [fee14]
  decide +kernel

theorem profile14 :
    (List.range' 8 5).map (priceIs 14)=[2,5,2,1,2] := by
  rw [show priceIs 14 = _ from funext surveyed14.profile]
  unfold costOf
  simp only [fee14]
  decide +kernel

theorem readings14 :
    (List.range' 11 6).map (labelsAt 14 12)=[12,14,19,31,60,120] := by
  have eq : (List.range' 11 6).map (labelsAt 14 12) =
      (List.range' 11 6).map (fun L => ∑ x∈seeds14.toFinset, 2^(L-(8+(12-x.2)))) := by
    apply List.map_congr_left
    intro L h
    have := List.mem_range'.mp h
    exact surveyed14.output le_rfl (by omega) 0
  rw [eq]
  decide +kernel

theorem center14 : priceIs 14 (fee 14)=1 := by
  rw [fee14,surveyed14.profile]
  unfold costOf
  rw [fee14]
  decide +kernel

theorem three14 {d : ℕ} (lo : 12≤d) :
    2*labelsAt 14 d (d-1)+labelsAt 14 d (d+1) =
      3*labelsAt 14 d d+1 := by
  have h := surveyed14.ready.three lo (by omega : 3+5≤d-1)
    (by omega : d-1+1+fee 14=fee 14+d)
  rw [show d-1+2=d+1 by omega,show d-1+1=d by omega,center14] at h
  exact h

theorem fee46 : fee 46=42 := fee_iff.mpr (by decide +kernel)

theorem surveyed46 : Surveyed 46 5 8 16 seeds46 := by
  refine ⟨by decide,by decide,verified46,?_,width13 (by decide) 0,
    (sees46 _).mpr (by decide),?_⟩
  · intro x h
    exact of_decide_eq_true (List.all_eq_true.mp
      (show seeds46.all (fun a => decide (a.2≤16))=true by decide +kernel) x h)
  · rw [(roots46 (le_refl 9)).2]
    decide +kernel

theorem peak46 : peak 46=45 := by
  rw [surveyed46.maximum]
  unfold costOf
  rw [fee46]
  decide +kernel

theorem profile46 :
    (List.range' 37 9).map (priceIs 46)=[4,4,11,10,8,0,3,2,2] := by
  rw [show priceIs 46 = _ from funext surveyed46.profile]
  unfold costOf
  simp only [fee46]
  decide +kernel

theorem readings46 :
    (List.range' 13 10).map (labelsAt 46 16)=[44,46,52,67,97,165,311,614,1224,2448] := by
  have eq : (List.range' 13 10).map (labelsAt 46 16) =
      (List.range' 13 10).map (fun L => ∑ x∈seeds46.toFinset, 2^(L-(13+(16-x.2)))) := by
    apply List.map_congr_left
    intro L h
    have := List.mem_range'.mp h
    exact surveyed46.output le_rfl (by omega) 0
  rw [eq]
  decide +kernel

theorem center46 : priceIs 46 (fee 46)=0 := by
  rw [fee46,surveyed46.profile]
  unfold costOf
  rw [fee46]
  decide +kernel

theorem three46 {d : ℕ} (lo : 16≤d) :
    2*labelsAt 46 d (d-1)+labelsAt 46 d (d+1) =
      3*labelsAt 46 d d := by
  have h := surveyed46.ready.three lo (by omega : 5+8≤d-1)
    (by omega : d-1+1+fee 46=fee 46+d)
  rw [show d-1+2=d+1 by omega,show d-1+1=d by omega,center46] at h
  exact h

end Window.Derivative
