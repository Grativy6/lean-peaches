import WholeSums

namespace RootPatterns
open WholeSums Orchard Stripes.Slide Finset Window.Roots
open scoped Classical

theorem supplied : sparseInput deficit := Orchard.source

theorem copies_in_every_window (B q : Nat) :
    ∃ N : Nat, ∀ a n, N≤n → q*(misses deficit B a n).card<n :=
  uniform_law deficit supplied B q

theorem original : everyPattern deficit := original_law deficit rfl

theorem increases (b u : Nat) (h : deficit (b+u)=deficit b) :
    (places (b+u)).card=(places b).card+u :=
  (roots_law (fun n => (places n).card) Stripes.Density.root_cap b u).mp h

theorem every_finite_sum (s : Finset Nat) :
    ∃ T, thick T ∧ ∀ r : Finset Nat, (∀ i∈r, T i) →
      ∀ b∈s, (places (b+value r)).card=(places b).card+value r := by
  obtain ⟨T,long,all⟩ := infinite_law deficit supplied (s.sup id)
  refine ⟨T,long,?_⟩
  intro r ok b m
  exact increases _ _ (all r ok b (show b≤s.sup id from le_sup (f:=id) m))

theorem local_positions (s : Finset Nat) :
    ∀ᶠ m : Nat in Filter.atTop, ∃ keys : Finset Nat,
      keys⊆range (m/3) ∧ m/3≤keys.card+cost s ∧
      ∀ r⊆keys, ∀ b∈s, (places (b+2^m*value r)).card=(places b).card+2^m*value r := by
  filter_upwards [multiplier_law s] with m cap
  let keys := range (m/3) \ (changes s m).image Nat.log2
  have h := card_sdiff_add_card_inter (range (m/3)) ((changes s m).image Nat.log2)
  have bound := (card_le_card (inter_subset_right (s₁:=range (m/3))
    (s₂:=(changes s m).image Nat.log2))).trans (card_image_le.trans cap)
  rw [card_range] at h
  refine ⟨keys,sdiff_subset,by unfold keys;omega,?_⟩
  intro r use b mem
  apply increases
  rcases eq_empty_or_nonempty r with rfl|positive
  · simp [value]
  have sm := short (s:=r) (w:=m/3) fun i hi => mem_range.mp (mem_sdiff.mp (use hi)).1
  have skip : value r∉changes s m := fun e =>
    (mem_sdiff.mp (use (leading positive))).2 (mem_image.mpr ⟨_,e,rfl⟩)
  by_cases z : value r=0
  · simp [z]
  exact (copied (by omega : 1≤value r) sm.le).mp skip b mem

theorem all_four (t : Nat) (h : t<16) :
    (places (16+2*t)).card=(if t=15 then 44 else 16+2*t) := by
  have p := Orchard.count t h
  have := Stripes.Density.root_cap (16+2*t)
  unfold experiment deficit at p
  split_ifs at * <;> omega

end RootPatterns
