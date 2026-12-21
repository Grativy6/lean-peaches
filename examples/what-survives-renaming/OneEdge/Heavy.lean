import OneEdge.ClosedTail

/-! Five trivalent vertices suffice to distinguish the second family from
every graph isomorphic to a member of the first closed pair. -/
namespace OneEdge.Cut
open SimpleGraph Finset
open scoped Classical

def Five {α : Type} [Fintype α] (g : World α) :=
  ∃ f : Fin 5 → α, Function.Injective f ∧ ∀ i, g.val.degree (f i) = 3

theorem Five.transfer {α β : Type} [Fintype α] [Fintype β] {g : World α} {h : World β}
    (hg : Five g) (e : g.val ≃g h.val) : Five h := by
  obtain ⟨f,inj,d⟩ := hg
  exact ⟨e ∘ f,e.injective.comp inj,fun i => (e.degree_eq _).trans (d i)⟩

namespace Tail
theorem light (k : ℕ) (b : Bool) : ¬ Five (world k false b) := by
  rintro ⟨f,inj,d⟩
  let S : Finset (W k) := {c 0,c 3,c 4,p (Fin.last k)}
  have bound : S.card = 4 := by simp [S,c,p]
  have cover (x : W k) (dx : (net k false b).degree x = 3) : x ∈ S := by
    rcases x with x|i|u
    · rw [coreDegree] at dx
      have h : ∀ x, valence false x = 3 → x = 0 ∨ x = 3 ∨ x = 4 := by decide
      rcases h x dx with rfl|rfl|rfl <;> simp [S]
    · rw [pathDegree] at dx
      have last : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; split at dx <;> omega)
      rw [last]
      simp [S]
    · rw [tipDegree] at dx
      split at dx <;> omega
  have sub : univ.image f ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact cover _ (d i)
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,bound] at le
  omega

theorem heavy (k : ℕ) (b : Bool) : Five (world k true b) := by
  refine ⟨c,Sum.inl_injective,fun i => ?_⟩
  change (net k true b).degree (c i) = 3
  rw [coreDegree]
  exact (show ∀ j, valence true j = 3 by decide) i

theorem outside {α : Type} [Fintype α] {q : World α} (hq : Five q) (k : ℕ) :
    ¬ CopyOf (world k false) q := by
  rintro ⟨t,⟨e⟩⟩
  exact light k t (hq.transfer e.symm)

theorem large {α : Type} [Fintype α] [DecidableEq α] (k : ℕ)
    (sz : Fintype.card α = k+8) (pos : 0 < k) : Freedom α := by
  let e : α ≃ W k := Fintype.equivOfCardEq (sz.trans (size k).symm)
  exact separate _ (closed k false) (switch false (by simp))
    (switch (k := k) true (fun _ => pos)) (outside (heavy k false) k) e e

end Tail
end OneEdge.Cut
