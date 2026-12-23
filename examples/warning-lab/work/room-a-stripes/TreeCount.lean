import CertifiedLeaf

noncomputable section
namespace Stripes.Tree
open Polynomial Window.Settling Finset
open scoped Classical

def tags (k a d : ℕ) := (range (k+1)).filter (fun i => i%2^d=a)
def actual (k a d : ℕ) :=
  (points (segment k k)).filter (fun z => view d z = view d (a:D))

theorem tag_split (k a d : ℕ) :
    (tags k a d).card ≤ (tags k a (d+1)).card + (tags k (a+2^d) (d+1)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  obtain ⟨mem,eq⟩ := mem_filter.mp hj
  have rem : (j%2^(d+1))%2^d=a := by rw [Nat.mod_mod_of_dvd j (pow_dvd_pow _ (by omega)),eq]
  have lt := Nat.mod_lt j (Nat.two_pow_pos (d+1))
  rw [pow_succ] at lt
  by_cases low : j%2^(d+1)<2^d
  · rw [Nat.mod_eq_of_lt low] at rem
    exact mem_union_left _ (mem_filter.mpr ⟨mem,rem⟩)
  · rw [Nat.mod_eq_sub_mod (by omega : 2^d ≤ j%2^(d+1)),
         Nat.mod_eq_of_lt (by omega)] at rem
    exact mem_union_right _ (mem_filter.mpr ⟨mem,by omega⟩)

theorem actual_split (k a d : ℕ) (lo : a < 2^d) :
    (actual k a (d+1)).card + (actual k (a+2^d) (d+1)).card ≤ (actual k a d).card := by
  have diff : Disjoint (actual k a (d+1)) (actual k (a+2^d) (d+1)) := by
    apply disjoint_left.mpr
    intro z l r
    have eq := (mem_filter.mp l).2.symm.trans (mem_filter.mp r).2
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff,pow_succ] at eq
    have ne := eq.eq_of_lt_of_lt (by omega) (by omega)
    omega
  rw [←card_union_of_disjoint diff]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨mem,eq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem,coarsen (Nat.le_succ _) eq⟩
  · obtain ⟨mem,eq⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem,(coarsen (Nat.le_succ _) eq).trans ?_⟩
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact Nat.add_mod_right _ _

variable {k a d c v code H x : ℕ}

theorem early_bound (low : a < 2^d) (limit : c < a+2^d) :
    (tags c a d).card ≤ early a c := by
  have first (i : ℕ) (mem : i ∈ tags c a d) : i=a ∧ a≤c := by
    obtain ⟨h,rem⟩ := mem_filter.mp mem
    have le := mem_range_succ_iff.mp h
    have lb : a ≤ i := rem ▸ Nat.mod_le i (2^d)
    have co : a ≡ i [MOD 2^d] := by rw [Nat.ModEq,Nat.mod_eq_of_lt low,rem]
    have dv := (Nat.modEq_iff_dvd' lb).mp co
    have eq : i=a := by
      by_contra ne
      have := Nat.le_of_dvd (by omega : 0 < i-a) dv
      omega
    omega
  unfold early
  split
  · exact card_le_one.mpr fun i hi j hj => (first i hi).1.trans (first j hj).1.symm
  · have empty : tags c a d=∅ := eq_empty_iff_forall_notMem.mpr
      (fun i hi => by have := (first i hi).2; omega)
    simp [empty]

theorem distinct_points (test : accept k a d c v code H x) (S : Finset ℕ)
    (request : ∀ y ∈ S, Wanted k a d c code x y) :
    S.card ≤ (actual k a d).card := by
  have lo : d ≤ H := by
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at test
    exact test.1.1.1.2.2.1
  apply card_le_card_of_surjOn (fun z : D => (view H z).val)
  intro y hy
  obtain ⟨lt,fit,deg⟩ := accepted test (request _ hy)
  obtain ⟨z,root,eq⟩ := to_point deg
  refine ⟨z,mem_filter.mpr ⟨root,(coarsen lo eq).trans ?_⟩,?_⟩
  · rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact show y ≡ a [MOD 2^d] by rw [Nat.ModEq,←fit,Nat.mod_mod]
  · change (view H z).val = y
    rw [eq,map_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt lt]

theorem leaf_bound (test : accept k a d c v code H x) :
    extra code + (tags k a d).card ≤ early a c + (actual k a d).card := by
  have info := test
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at info
  obtain ⟨⟨⟨⟨_,_,_,wide,_,lo,limit⟩, _⟩,_⟩,prior⟩ := info
  let S := (tags k a d).filter (fun y => c<y)
  have cover : tags k a d ⊆ tags c a d ∪ S := by
    intro y hy
    by_cases h : c < y
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range_succ_iff.mpr (by omega),
        (mem_filter.mp hy).2⟩)
  have cost := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (early_bound lo limit) _))
  have req (y : ℕ) (h : y ∈ S) : Wanted k a d c code x y := by
    obtain ⟨tag,lt⟩ := mem_filter.mp h
    obtain ⟨mem,fit⟩ := mem_filter.mp tag
    exact Or.inl ⟨fit,lt,mem_range_succ_iff.mp mem⟩
  by_cases z : code=0
  · have count := distinct_points test S req
    rw [extra,ite_eq_left z]
    omega
  · have free := (prior.resolve_left z).1.2.2
    have out : x ∉ S := by
      intro h
      obtain ⟨tag,lt⟩ := mem_filter.mp h
      have le := mem_range_succ_iff.mp (mem_filter.mp tag).1
      omega
    have count : (insert x S).card ≤ (actual k a d).card := by
      apply distinct_points test
      intro y hy
      exact (mem_insert.mp hy).elim (fun eq => Or.inr ⟨z,eq⟩) (req y)
    rw [card_insert_of_notMem out] at count
    rw [extra,ite_eq_right z]
    omega

theorem certified {s : Cover} (validity : valid k a d s) (lo : a < 2^d) :
    (tally a d s).1 + (tags k a d).card ≤
      (tally a d s).2 + (actual k a d).card := by
  induction s generalizing a d with
  | leaf c v code H x => exact leaf_bound (by simpa only [valid] using validity)
  | fork p q left right =>
    simp only [valid,Bool.and_eq_true] at validity
    have l := left validity.1 (by rw [pow_succ];omega)
    have r := right validity.2 (by rw [pow_succ];omega)
    have u := tag_split k a d
    have v := actual_split k a d lo
    rw [tally]
    dsimp only
    omega

theorem certificate_lower {s : Cover} (good : valid k 0 0 s) :
    (tally 0 0 s).1 + (k+1) ≤ (tally 0 0 s).2 + (Window.Roots.places k).card := by
  have h := certified good (by decide)
  have all : tags k 0 0 = range (k+1) := by simp [tags,Nat.mod_one]
  rw [all,card_range] at h
  rw [census_eq]
  exact h.trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)

end Stripes.Tree
