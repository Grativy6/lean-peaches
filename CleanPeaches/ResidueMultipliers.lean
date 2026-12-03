module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Counting scalar multipliers after a finite cut

A finite pencil model for the ideal budget. Each accepted scalar residue annihilates every
listed signed coordinate modulo a positive q. The calculation applies at composite moduli too.
-/

@[expose] public section

namespace CleanPeaches.ResidueMultipliers

/-- The running gcd used by the reader, starting at the modulus. -/
def content (q : ℕ) (xs : List ℤ) : ℕ := xs.foldl (fun g a ↦ Nat.gcd g a.natAbs) q

theorem content_dvd (q : ℕ) (xs : List ℤ) : content q xs ∣ q := by
  induction xs generalizing q with
  | nil => exact dvd_refl _
  | cons x xs ih => exact (ih (q.gcd x.natAbs)).trans (Nat.gcd_dvd_left _ _)

private theorem test_fold (q a seed : ℕ) (xs : List ℤ) :
    q ∣ a * content seed xs ↔ q ∣ a * seed ∧ ∀ x ∈ xs, q ∣ a * x.natAbs := by
  induction xs generalizing seed with
  | nil => simp [content]
  | cons x xs ih =>
    change q ∣ a * content (seed.gcd x.natAbs) xs ↔ _
    rw [ih, ← Nat.gcd_mul_left, Nat.dvd_gcd_iff]
    simp [and_assoc]

/-- Every accepted multiplier is a multiple of the stride q/g, and every such multiple passes. -/
theorem accepts_iff {q : ℕ} (hq : 0 < q) (a : ℕ) (xs : List ℤ) :
    (∀ x ∈ xs, (q : ℤ) ∣ (a : ℤ) * x) ↔ q / content q xs ∣ a := by
  have hx (x : ℤ) : (q : ℤ) ∣ (a : ℤ) * x ↔ q ∣ a * x.natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul]
    rfl
  simp_rw [hx]
  have htest := test_fold q a q xs
  rw [and_iff_right (dvd_mul_left q a)] at htest
  rw [← htest]
  have hg := content_dvd q xs
  calc q ∣ a * content q xs ↔ q / content q xs * content q xs ∣ a * content q xs := by
        rw [Nat.div_mul_cancel hg]
    _ ↔ _ := Nat.mul_dvd_mul_iff_right (Nat.pos_of_dvd_of_pos hg hq)

/-- The stride enumerates all accepted residue representatives in the range 0 to q−1 once. -/
def enumerate {q : ℕ} (hq : 0 < q) (xs : List ℤ) :
    Fin (content q xs) ≃ {a : Fin q // ∀ x ∈ xs, (q : ℤ) ∣ (a.val : ℤ) * x} := by
  let g := content q xs
  let step := q / g
  have hg : g ∣ q := content_dvd q xs
  have hstep : 0 < step := Nat.div_pos (Nat.le_of_dvd hq hg) (Nat.pos_of_dvd_of_pos hg hq)
  have hsize : g * step = q := Nat.mul_div_cancel' hg
  refine {
    toFun := fun k ↦ ⟨⟨k.val * step, (Nat.mul_lt_mul_of_pos_right k.isLt hstep).trans_eq hsize⟩,
      (accepts_iff hq _ xs).2 (dvd_mul_left _ _)⟩
    invFun := fun a ↦ ⟨a.val.val / step, (Nat.div_lt_iff_lt_mul hstep).2 (a.val.isLt.trans_eq hsize.symm)⟩
    left_inv := fun k ↦ Fin.ext (Nat.mul_div_cancel k.val hstep)
    right_inv := fun a ↦ Subtype.ext (Fin.ext (Nat.div_mul_cancel ((accepts_iff hq _ xs).1 a.prop))) }

/-- The number of scalar residues annihilating the supplied list is its gcd with the modulus. -/
theorem count {q : ℕ} (hq : 0 < q) (xs : List ℤ) :
    Nat.card {a : Fin q // ∀ x ∈ xs, (q : ℤ) ∣ (a.val : ℤ) * x} = content q xs := by
  simpa using Nat.card_congr (enumerate hq xs).symm

end CleanPeaches.ResidueMultipliers
