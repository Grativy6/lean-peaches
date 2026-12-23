import BundleRows0
import BundleRows1
import BundleRows2
import BundleRows3
import BundleRows4
import BundleRows5
import BundleRows6
import BundleRows7
import BundleRows8
import BundleSound
import RunCensus
import EveryInterval
import RepeatConsequences

namespace Stripes.Bundle
open Window.Roots

theorem initial : Covers 0 2049 :=
  join batch0 (join batch256 (join batch512 (join batch768
    (join batch1024 (join batch1280 (join batch1536 batch1792))))))

theorem exact_from {k : ℕ} (under : k < 2049) :
    (places k).card+charge k=k := by
  obtain ⟨z,checkedRow⟩ := initial k (Nat.zero_le _) under
  apply le_antisymm _ (lower_count checkedRow)
  unfold charge
  split
  · rename_i predicted
    apply Run.prediction
    · omega
    rw [Nat.mod_eq_of_lt (by omega : k<16384)]
    exact predicted.2
  simpa using Density.root_cap k

theorem exact_census {k : ℕ} (small : k≤2048) :
    (places k).card + (if Run.predicts k then 2 else 0) = k := by
  have ans := exact_from (k:=k) (by omega)
  unfold charge at ans
  simp only [small,true_and] at ans
  exact ans

theorem exact_count :
    let inputs := (List.range 2049).filter Run.predicts
    inputs.length=127 ∧ inputs.Nodup ∧
    ∀ k ≤ 2048, (places k).card+(if k∈inputs then 2 else 0)=k := by
  refine ⟨Run.size127,List.nodup_range.filter _,?_⟩
  intro k small
  simp only [List.mem_filter,List.mem_range,show k<2049 by omega,true_and]
  exact exact_census small

theorem full_6063 : Slide.fullBlock 6063 := by
  intro j low
  obtain ⟨z,checkedRow⟩ := batch6063 (6063+j) (by omega) (by omega)
  have bound := lower_count checkedRow
  have none : charge (6063+j)=0 := by
    rw [charge,ite_eq_right (by omega)]
  rw [none,add_zero] at bound
  exact (Density.root_cap _).antisymm bound

theorem maximum_length : Slide.fullBlock 6063 ∧
    ∀ s, ∃ k, s ≤ k ∧ k < s+45 ∧ (places k).card+2 ≤ k :=
  ⟨full_6063,Intervals.every_forty_five⟩

end Stripes.Bundle
