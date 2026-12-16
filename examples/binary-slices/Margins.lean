import Coverage

/-! Two empty end margins improve the estimate for the smallest
private slice. Disjoint masks are assumed in this file. -/
namespace BinarySlices
open Finset

variable {V : Type} {S : Finset V} {w : V → ℝ} {d : ℝ}

noncomputable def mass (w : V → ℝ) (S : Finset V) := ∑ i ∈ S, w i

def apart (w : V → ℝ) (S : Finset V) (d : ℝ) :=
  ∀ A ⊆ S, ∀ B ⊆ S, A ≠ B →
    mass w A + d ≤ mass w B ∨ mass w B + d ≤ mass w A

theorem width {I : Type} (f : I → ℝ) (s : Finset I) (d a b : ℝ)
    (live : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i + d ≤ f j ∨ f j + d ≤ f i)
    (low : ∀ i ∈ s, a ≤ f i) (high : ∀ i ∈ s, f i ≤ b) :
    ((s.card : ℝ)-1)*d ≤ b-a := by
  have u := SharedSlices.pack f s d b sep high
  have v := SharedSlices.pack (fun i => -f i) s d (-a)
    (fun i hi j hj ne => by
      rcases sep i hi j hj ne with h|h
      · right;linarith
      · left;linarith)
    (fun i hi => neg_le_neg (low i hi))
  rw [Finset.sum_neg_distrib] at v
  have pos : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr live
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem least_slice {x : V} (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (hx : x ∈ S) : d ≤ w x := by
  have z := spaced {x} (singleton_subset_iff.mpr hx) ∅ (empty_subset _) (by simp)
  simp only [mass,sum_singleton,sum_empty,zero_add] at z
  rcases z with a|a
  · linarith [non x hx]
  exact a

theorem margins {x : V} (two : 2 ≤ S.card) (non : ∀ i ∈ S, 0 ≤ w i)
    (spaced : apart w S d) (hx : x ∈ S) (low : ∀ i ∈ S, w x ≤ w i) :
    ((2:ℝ)^S.card - 3)*d + 2*w x ≤ mass w S := by
  classical
  let middle := (S.powerset.erase ∅).erase S
  have ne : S ≠ ∅ := ne_empty_of_mem hx
  have top : S ∈ S.powerset.erase ∅ := mem_erase.mpr ⟨ne,mem_powerset.mpr (Subset.refl _)⟩
  have bottom : (∅ : Finset V) ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  have card : middle.card + 2 = 2^S.card := by
    rw [←card_powerset]
    exact (congrArg (· + 1) (card_erase_add_one top)).trans (card_erase_add_one bottom)
  have live : middle.Nonempty := by
    have large : 4 ≤ (2:ℕ)^S.card := Nat.pow_le_pow_right (by decide : 0 < 2) two
    exact Finset.card_pos.mp (by omega)
  have info (A : Finset V) (h : A ∈ middle) : A ≠ S ∧ A ≠ ∅ ∧ A ⊆ S := by
    simpa only [middle,mem_erase,mem_powerset] using h
  have min (T : Finset V) (sub : T ⊆ S) (active : T.Nonempty) : w x ≤ mass w T := by
    obtain ⟨i,hi⟩ := active
    exact (low _ (sub hi)).trans (single_le_sum (f:=w) (fun j hj => non j (sub hj)) hi)
  have lower (A : Finset V) (h : A ∈ middle) : w x ≤ mass w A :=
    min A (info A h).2.2 (ne_empty_iff_nonempty.mp (info A h).2.1)
  have upper (A : Finset V) (h : A ∈ middle) : mass w A ≤ mass w S - w x := by
    obtain ⟨diff,_,sub⟩ := info A h
    have live : (S \ A).Nonempty := sdiff_nonempty.mpr fun le => diff (Subset.antisymm sub le)
    have v := min _ sdiff_subset live
    unfold mass at v ⊢
    linarith [sum_sdiff sub (f:=w)]
  have est := width (mass w) middle d (w x) (mass w S-w x) live
    (fun A hA B hB => spaced A (info A hA).2.2 B (info B hB).2.2) lower upper
  have eq : (middle.card : ℝ) + 2 = 2^S.card := by exact_mod_cast card
  rw [←eq]
  linarith

end BinarySlices
