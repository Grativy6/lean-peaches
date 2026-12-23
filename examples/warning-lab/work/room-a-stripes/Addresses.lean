import TreeCount

noncomputable section
namespace Stripes.Tree
open Finset Window.Settling
open scoped Classical

variable {k a d c v code H x : ℕ}

def labels (k a d c code x : ℕ) :=
  let late := (tags k a d).filter (fun y => c < y)
  if code=0 then late else insert x late

theorem label_iff {y : ℕ} : y ∈ labels k a d c code x ↔ Wanted k a d c code x y := by
  by_cases z : code=0
  · simp [labels,z,Wanted,tags,and_comm,and_assoc,and_left_comm]
  · simp [labels,z,Wanted,tags,and_comm,and_assoc,and_left_comm,or_comm]

theorem many_labels (test : accept k a d c v code H x) :
    extra code + (tags k a d).card ≤ early a c + (labels k a d c code x).card := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨⟨_,_,_,_,_,lo,limit⟩, _⟩,_⟩,prior⟩ := test
  let S := (tags k a d).filter (fun y => c < y)
  have cover : tags k a d ⊆ tags c a d ∪ S := by
    intro y hy
    by_cases h : c < y
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range_succ_iff.mpr (by omega),
        (mem_filter.mp hy).2⟩)
  have cost := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (early_bound lo limit) _))
  change extra code + _ ≤ _ + (if code=0 then S else insert x S).card
  by_cases z : code=0
  · rw [extra,ite_eq_left z,ite_eq_left z];omega
  · have free := (prior.resolve_left z).1.2.2
    have out : x ∉ S := by
      intro h
      obtain ⟨tag,lt⟩ := mem_filter.mp h
      have le := mem_range_succ_iff.mp (mem_filter.mp tag).1
      omega
    rw [extra,ite_eq_right z,ite_eq_right z,card_insert_of_notMem out];omega

def word (H : ℕ) (z : D) := (view H z).val

theorem leaf_bijection (test : accept k a d c v code H x)
    (tight : early a c + (actual k a d).card ≤ extra code + (tags k a d).card) :
    (actual k a d).image (word H) = labels k a d c code x ∧
      Set.InjOn (word H) (actual k a d) := by
  have lo : d ≤ H := by
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at test
    exact test.1.1.1.2.2.1
  have cover : labels k a d c code x ⊆ (actual k a d).image (word H) := by
    intro y hy
    obtain ⟨lt,fit,deg⟩ := accepted test (label_iff.mp hy)
    obtain ⟨z,root,eq⟩ := to_point deg
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨root,(coarsen lo eq).trans ?_⟩,?_⟩
    · rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
      exact show y ≡ a [MOD 2^d] by rw [Nat.ModEq,←fit,Nat.mod_mod]
    · rw [word,eq,map_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt lt]
  have bound := Nat.le_of_add_le_add_left (tight.trans (many_labels test))
  have eq := eq_of_subset_of_card_le cover (card_image_le.trans bound)
  refine ⟨eq.symm,card_image_iff.mp ?_⟩
  exact le_antisymm card_image_le (bound.trans (card_le_card cover))

end Stripes.Tree
