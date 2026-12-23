import ShortCuts
namespace Window.Missing
open Window.Roots Window.Address Finset
noncomputable section
open scoped Classical

/-- Number of surplus readings and number of roots hidden by a merge. -/
def extras (m L d N : ℕ) := (words m L d N \ images m L).card
def merged (m L : ℕ) := (places (2*m)).card - (images m L).card

theorem balance {m L d N : ℕ} (right : (words m L d N).card=(places (2*m)).card) :
    extras m L d N=merged m L := by
  rw [extras,card_sdiff_of_subset (image_subset m L d N),right]
  rfl

theorem fake_iff {m L d N : ℕ} (right : (words m L d N).card=(places (2*m)).card) :
    ¬Faithful m L d N ↔ 0<merged m L := by
  have h : (images m L).card≤(places (2*m)).card := card_image_le
  rw [Faithful,merged]
  constructor
  · intro no
    by_contra! h'
    have e : (images m L).card=(places (2*m)).card := by omega
    exact no ⟨(eq_of_subset_of_card_le (image_subset m L d N) (by omega)).symm,
      card_image_iff.mp e⟩
  · rintro p ⟨e,_⟩
    rw [e] at right
    omega

theorem all14 (L d N : ℕ) :
    (words 7 L d N).card=12 ↔ Faithful 7 L d N ∨ (L=4 ∧ 3≤d ∧ d≤11) := by
  rw [same_count (by decide : 7%2=1),show 2*7=14 by rfl,exact14]
  by_cases hi : 5≤L
  · rw [count14_iff hi]
    omega
  by_cases e : L=4
  · subst L
    rw [at_four]
    omega
  have t := (tiny 14 L d N).trans (Nat.pow_le_pow_right (by decide) (by omega : L≤3))
  omega

theorem all46 (L d N : ℕ) :
    (words 23 L d N).card=44 ↔ Faithful 23 L d N ∨ (L=6 ∧ d=5) ∨
      (L=7 ∧ (d=9 ∨ d=10)) := by
  rw [same_count (by decide : 23%2=1),show 2*23=46 by rfl,exact46]
  by_cases hi : 9≤L
  · rw [count46_iff hi]
    unfold end46
    omega
  by_cases low : L<6
  · have t := (tiny 46 L d N).trans (Nat.pow_le_pow_right (by decide) (by omega : L≤5))
    omega
  interval_cases L
  · rw [at_six];omega
  · rw [at_seven];omega
  · have := at_eight d N
    omega

theorem fakes14 {d : ℕ} (lo : 3≤d) (hi : d≤11) (N : ℕ) :
    extras 7 4 d N=1 ∧ merged 7 4=1 ∧ ¬Faithful 7 4 d N := by
  have c := (all14 4 d N).mpr (.inr ⟨rfl,lo,hi⟩)
  have e : merged 7 4=1 := by
    rw [merged,root_map (by decide : 7%2=1),show 2*7=14 by rfl,
      (roots14 (by decide : 5≤5)).2,
      root_shorter (by decide) (by decide : 4≤5) (c:=12) (fun _ h => at14 h 0),
      count14.2.1]
  rw [←(roots14 (by decide : 5≤5)).2] at c
  exact ⟨(balance c).trans e,e,mt (exact14 _ _ _).mp (by omega)⟩

theorem fakes46 (N : ℕ) :
    (extras 23 6 5 N=3 ∧ merged 23 6=3) ∧
    ∀ d, d=9 ∨ d=10 → extras 23 7 d N=1 ∧ merged 23 7=1 := by
  have h : (places 46).card=44 := (roots46 (by decide : 9≤9)).2
  have e : merged 23 6=3 := by
    rw [merged,root_map (by decide : 23%2=1),show 2*23=46 by rfl,h,
      root_shorter (by decide) (by decide : 6≤9) (c:=11) (fun _ l => at46 l 0)]
    decide +kernel
  have f : merged 23 7=1 := by
    rw [merged,root_map (by decide : 23%2=1),show 2*23=46 by rfl,h,
      root_shorter (by decide) (by decide : 7≤9) (c:=11) (fun _ l => at46 l 0)]
    decide +kernel
  constructor
  · have a := (all46 6 5 N).mpr (.inr (.inl ⟨rfl,rfl⟩))
    exact ⟨(balance (a.trans h.symm)).trans e,e⟩
  · intro d dl
    have a := (all46 7 d N).mpr (.inr (.inr ⟨rfl,dl⟩))
    exact ⟨(balance (a.trans h.symm)).trans f,f⟩

end
end Window.Missing
