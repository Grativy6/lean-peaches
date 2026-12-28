import Compare46
namespace Window.Drift
open Window.K Window.Warning Window.Samples Window.Settling Window.Derivative Window.Missing Finset

-- Charge for one yes/no question, asked at the earlier depth only.
def visible (d w N r : ℕ) := r ∈ support 46 w d N

def guard (N w r : ℕ) :=
  ∀ d e t : ℕ, 8≤d → d<e →
    ((rows d (d-1+t)=rows e (e-1+t) ∧ ¬ visible d w N r) ↔ 12≤d)

theorem repair (N : ℕ) : guard N 6 10 := by
  intro d e t h u
  rw [repeat_iff h u,visible,ten]
  omega

theorem equal_short {w : ℕ} (hw : w≤5) (N : ℕ) :
    support 46 w 11 N = support 46 w 9 N := by
  refine eq_of_subset_of_card_le (stronger (by decide) _ _ _) ?_
  rw [arbitrary_start 46 w 9,arbitrary_start 46 w 11]
  change rows 9 w ≤ rows 11 w
  exact ((match_all w w).mpr (Or.inl ⟨hw,rfl⟩)).le

theorem unique_guard {w : ℕ} (N r : ℕ) (h : w≤6) :
    guard N w r ↔ w=6 ∧ r=10 := by
  constructor
  · intro ok
    have absent := ((ok 12 13 0 (by decide) (by decide)).mpr le_rfl).2
    unfold visible at absent
    rw [projected46 (by omega) (by decide),←projected46 (by omega) (le_refl 11)] at absent
    have old : visible 9 w N r := by
      by_contra no
      have echo := (repeat_iff (by decide : 8≤9) (by decide : 9<11) 0).mpr
        (Or.inr ⟨rfl,rfl⟩)
      exact (by decide : ¬ 12≤9) ((ok 9 11 0 (by decide) (by decide)).mp ⟨echo,no⟩)
    rcases h.eq_or_lt with e|u
    · subst w
      exact ⟨rfl,(only_ten _ _).mp ⟨old,absent⟩⟩
    · rw [equal_short (by omega) N] at absent
      exact (absent old).elim
  · rintro ⟨rfl,rfl⟩
    exact repair N

end Window.Drift
