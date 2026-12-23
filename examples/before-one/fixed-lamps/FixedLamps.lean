import BeforeOne
import Mathlib.Combinatorics.SetFamily.LYM

/-! A local answer to Before One. The original definitions are imported unchanged. -/
namespace BeforeOne.Desk
open Finset

variable {n m : ℕ}

def Fixed (n m : ℕ) :=
  ∃ see : Fin m → Fin n → Bool, ∀ x, CountOne (Fits see (pattern see x))

def seats (m : ℕ) := if m=0 then 0 else m.choose (m/2)

theorem upper {see : Fin m → Fin n → Bool} (h : Panel see) :
    n ≤ seats m := by
  unfold seats
  split
  · next z =>
    by_contra! pos
    obtain ⟨q,_⟩ := h.1 ⟨0,pos⟩
    have := q.isLt; omega
  let lit (x : Fin n) := univ.filter fun q => see q x = true
  have apart (x y : Fin n) (s : lit x ⊆ lit y) : x=y := by
    by_contra ne
    obtain ⟨q,a,b⟩ := h.2 y x (Ne.symm ne)
    have c := (mem_filter.mp (s (mem_filter.mpr ⟨mem_univ q,b⟩))).2
    exact Bool.noConfusion (a.symm.trans c)
  have inj : Function.Injective lit := fun x y eq => apart x y eq.subset
  have ant : IsAntichain (· ⊆ ·) ((univ.image lit : Finset _) : Set (Finset (Fin m))) := by
    intro _ hx _ hy ne sub
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact ne (congrArg lit (apart x y sub))
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using ant.sperner

theorem build (h : n ≤ seats m) : ∃ see : Fin m → Fin n → Bool, Panel see := by
  by_cases z : m=0
  · have none : n=0 := by simpa [seats,z] using h
    subst n
    exact ⟨fun _ _ => false, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  -- Use the upper middle layer so that even one lamp gives a nonempty label.
  let r := m-m/2
  let layer := powersetCard r (univ : Finset (Fin m))
  have size : Fintype.card (Fin n) ≤ Fintype.card ↥layer := by
    rw [Fintype.card_fin,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,
      Nat.choose_symm (by omega : m/2≤m)]
    simpa [seats,z] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  have count (x : Fin n) : (f x).val.card = r := (mem_powersetCard.mp (f x).property).2
  refine ⟨fun q x => decide (q∈(f x).val),?_,?_⟩
  · intro x
    obtain ⟨q,inQ⟩ := card_pos.mp ((count x).symm ▸ (by unfold r;omega : 0<r) :
      0<(f x).val.card)
    exact ⟨q,decide_eq_true inQ⟩
  intro x y ne
  have no : ¬ (f y).val ⊆ (f x).val := by
    intro sub
    exact ne (f.injective (Subtype.ext (eq_of_subset_of_card_le sub
      (by rw [count,count])).symm))
  obtain ⟨q,a,b⟩ := not_subset.mp no
  exact ⟨q,decide_eq_false b,decide_eq_true a⟩

theorem fixed_iff (n m : ℕ) : Fixed n m ↔ n ≤ seats m := by
  constructor
  · rintro ⟨see,ok⟩
    exact upper ((panel_iff see).mp ok)
  intro enough
  obtain ⟨see,ok⟩ := build enough
  exact ⟨see,(panel_iff see).mpr ok⟩

def AdaptiveAt (n k : ℕ) :=
  ∃ t : Adaptive.Tree (Fin n) (k+1), Adaptive.Correct t

theorem seventeen :
    (Fixed 17 6 ∧ ¬Fixed 17 5) ∧ (AdaptiveAt 17 5 ∧ ¬AdaptiveAt 17 4) := by
  simp only [fixed_iff,AdaptiveAt,Adaptive.capacity]
  decide

theorem forty_two :
    (Fixed 42 8 ∧ ¬Fixed 42 7) ∧ (AdaptiveAt 42 6 ∧ ¬AdaptiveAt 42 5) := by
  simp only [fixed_iff,AdaptiveAt,Adaptive.capacity]
  decide

end BeforeOne.Desk
