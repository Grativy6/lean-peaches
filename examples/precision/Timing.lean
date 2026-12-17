import CleanPeaches.Translation.Precision
import Mathlib.Tactic

/-! Knowing the delivered reading changes what one bit can do. -/
namespace TagTiming
open CleanPeaches.Precision CleanPeaches.CorpusReceipt

/-- The reader learns one excluded door. The target is the actual door. -/
def except (door shown : Fin 3) := door ≠ shown

def afterTag (e : Event except) : Fin 2 :=
  if e.val.1 = e.val.2 + 1 then 0 else 1

theorem one_after : Decodes shown (answer id) afterTag := by
  apply (decodes_iff ..).mpr
  rintro ⟨⟨u,y⟩,h⟩ ⟨⟨v,z⟩,k⟩ same tag
  change y = z at same
  subst z
  change u = v
  change u ≠ y at h
  change v ≠ y at k
  change ((if u = y+1 then 0 else 1 : Fin 2) =
    (if v = y+1 then 0 else 1 : Fin 2)) at tag
  exact (by decide : ∀ i j t : Fin 3, i ≠ t → j ≠ t →
    ((if i = t+1 then 0 else 1 : Fin 2) = (if j = t+1 then 0 else 1 : Fin 2)) →
      i = j) u v y h k tag

theorem none_fails : ¬readable except id := by
  rw [readable_iff]
  exact fun h ↦ (by decide : (0:Fin 3) ≠ 1) (h 0 1 2 (by unfold except;decide) (by unfold except;decide))

theorem one_before_fails (tag : Fin 3 → Fin 2) :
    ¬ Decodes (shown (allows:=except)) (answer id) (fun e ↦ tag e.val.1) := by
  rw [fixed_tag_iff]
  intro ok
  have inject : Function.Injective tag := by
    intro i j same
    obtain ⟨t,a,b⟩ := (by decide : ∀ i j : Fin 3, ∃ t, i ≠ t ∧ j ≠ t) i j
    exact ok i j t a b same
  have h := Fintype.card_le_of_injective tag inject
  simp at h

theorem two_before :
    Decodes (shown (allows:=except)) (answer id) (fun e ↦ (e.val.1.castLE (by decide) : Fin 4)) := by
  rw [fixed_tag_iff]
  intro x u _ _ _ eq
  exact Fin.ext (congrArg (@Fin.val 4) eq)

end TagTiming
