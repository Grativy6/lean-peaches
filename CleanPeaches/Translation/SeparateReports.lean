module

public import CleanPeaches.Translation.OverlapBits
import Mathlib.Tactic

/-! Two simultaneous deterministic reports. Each sees only its own set.
The universe and the two sizes are public. Every pair of these sizes is possible. -/

@[expose] public section
open Finset CleanPeaches.CorpusReceipt
open scoped Classical

namespace CleanPeaches.SeparateReports

variable {α : Type*} [DecidableEq α] {A : Finset α} {r s : ℕ}

abbrev Pick (A : Finset α) (r : ℕ) := ↥(A.powersetCard r)

theorem add_one (S T : Finset α) (x : α) (hx : x ∉ T) :
    #(S ∩ insert x T) = #(S ∩ T) + if x ∈ S then 1 else 0 := by
  by_cases h : x ∈ S
  · have e : S ∩ insert x T = insert x (S ∩ T) := by ext; simp; grind
    rw [e, card_insert_of_notMem (by simp [hx]), ite_eq_left h]
  · have e : S ∩ insert x T = S ∩ T := by ext; simp; grind
    rw [e, ite_eq_right h, add_zero]

/-- Distinct r-sets are distinguished by some s-set, for every interior s.
Exchange just one test row while keeping the other s-1 test rows fixed. -/
theorem distinguished (hs : 0 < s) (hs' : s < #A) {S U : Pick A r}
    (agree : ∀ T : Pick A s, #(S.val ∩ T.val) = #(U.val ∩ T.val)) : S = U := by
  obtain ⟨hS,cS⟩ := mem_powersetCard.mp S.property
  obtain ⟨hU,cU⟩ := mem_powersetCard.mp U.property
  apply Subtype.ext
  by_contra hne
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp
    (show ¬S.val ⊆ U.val from fun h ↦ hne (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp
    (show ¬U.val ⊆ S.val from fun h ↦ hne (eq_of_subset_of_card_le h (by omega)).symm)
  have hxy : x ≠ y := by rintro rfl; contradiction
  have hin : ({x,y} : Finset α) ⊆ A := by
    exact insert_subset (hS hx) (singleton_subset_iff.mpr (hU hy))
  have hc : #(A \ {x,y}) = #A - 2 := by rw [card_sdiff_of_subset hin]; simp [hxy]
  obtain ⟨R,hR,cR⟩ := exists_subset_card_eq (show s - 1 ≤ #(A \ {x,y}) by omega)
  have tx : x ∉ R := fun h ↦ (mem_sdiff.mp (hR h)).2 (by simp)
  have ty : y ∉ R := fun h ↦ (mem_sdiff.mp (hR h)).2 (by simp)
  have test (z : α) (hz : z ∈ A) (h : z ∉ R) :
      #(S.val ∩ R) + (if z ∈ S.val then 1 else 0) =
        #(U.val ∩ R) + (if z ∈ U.val then 1 else 0) := by
    rw [← add_one S.val R z h, ← add_one U.val R z h]
    exact agree ⟨insert z R, mem_powersetCard.mpr
      ⟨insert_subset hz (hR.trans sdiff_subset), by rw [card_insert_of_notMem h]; omega⟩⟩
  have ex := test x (hS hx) tx
  have ey := test y (hU hy) ty
  rw [ite_eq_left hx, ite_eq_right hx'] at ex
  rw [ite_eq_right hy', ite_eq_left hy] at ey
  omega

/-- Each room writes one fixed-width message. A reader sees the pair. -/
def fits (A : Finset α) (r s b c : ℕ) : Prop :=
  ∃ left : Pick A r → Fin (2^b), ∃ right : Pick A s → Fin (2^c),
    Decodes (fun _ : Pick A r × Pick A s ↦ ()) (fun p ↦ #(p.1.val ∩ p.2.val))
      (fun p ↦ (left p.1, right p.2))

theorem fits_iff (hr : 0 < r) (hr' : r < #A) (hs : 0 < s) (hs' : s < #A) (b c : ℕ) :
    fits A r s b c ↔
      Nat.clog 2 ((#A).choose r) ≤ b ∧ Nat.clog 2 ((#A).choose s) ≤ c := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  constructor
  · rintro ⟨left,right,h⟩
    have sep := (decodes_iff ..).mp h
    have li : Function.Injective left := by
      intro S U e
      apply distinguished hs hs'
      intro T
      exact sep (S,T) (U,T) rfl (Prod.ext e rfl)
    have ri : Function.Injective right := by
      intro S U e
      apply distinguished hr hr'
      intro T
      rw [inter_comm S.val, inter_comm U.val]
      exact sep (T,S) (T,U) rfl (Prod.ext rfl e)
    exact ⟨by simpa [Pick] using Fintype.card_le_of_injective left li,
      by simpa [Pick] using Fintype.card_le_of_injective right ri⟩
  · rintro ⟨h,k⟩
    obtain ⟨left⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Pick A r) ≤ Fintype.card (Fin (2^b)) by simpa [Pick] using h)
    obtain ⟨right⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Pick A s) ≤ Fintype.card (Fin (2^c)) by simpa [Pick] using k)
    refine ⟨left,right,(decodes_iff ..).mpr ?_⟩
    intro x y _ he
    have hxy : x = y := Prod.ext (left.injective (congrArg Prod.fst he))
      (right.injective (congrArg Prod.snd he))
    rw [hxy]

/-- An empty or full report already forces the overlap. The other side also owes no bits. -/
theorem boundary (edge : r = 0 ∨ s = 0 ∨ r = #A ∨ s = #A) (b c : ℕ) :
    fits A r s b c := by
  have fixed (x : Pick A r × Pick A s) : #(x.1.val ∩ x.2.val) = min r s := by
    obtain ⟨hS,cS⟩ := mem_powersetCard.mp x.1.property
    obtain ⟨hT,cT⟩ := mem_powersetCard.mp x.2.property
    have h := OverlapBits.bounds hS hT
    have h1 := card_le_card hS
    have h2 := card_le_card hT
    unfold OverlapBits.lower OverlapBits.upper at h
    omega
  refine ⟨fun _ ↦ ⟨0, by positivity⟩, fun _ ↦ ⟨0, by positivity⟩, (decodes_iff ..).mpr ?_⟩
  intro x y _ _
  exact (fixed x).trans (fixed y).symm

end CleanPeaches.SeparateReports
