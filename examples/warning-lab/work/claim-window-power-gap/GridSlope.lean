import Mathlib.Tactic
noncomputable section
namespace Window.PowerGap
open Finset

variable {B D N i j q a : ℕ}

/-- A rational approximation to N/D, with the error cleared. -/
structure Close (B N D q a : ℕ) : Prop where
  positive : 0<q
  fits : q≤B
  below : B*(q*N)≤B*(a*D)+D
  above : B*(a*D)≤B*(q*N)+D

theorem one_bin (pos : 0<D) (eq : B*(i*N%D)/D=B*(j*N%D)/D) :
    B*(i*N%D)≤B*(j*N%D)+D := by
  have u := Nat.mod_add_div (B*(i*N%D)) D
  have v := Nat.mod_add_div (B*(j*N%D)) D
  have w := Nat.mod_lt (B*(i*N%D)) pos
  rw [eq] at u
  omega

theorem close_pair (pos : 0<D) (le : i < j) (hi : j≤B)
    (eq : B*(i*N%D)/D=B*(j*N%D)/D) :
    Close B N D (j-i) (j*N/D-i*N/D) := by
  have boxes (x : ℕ) :
      B*(x*N)=B*(x*N/D*D)+B*(x*N%D) := by
    rw [←mul_add,mul_comm _ D,Nat.div_add_mod]
  have u := boxes i
  have v := boxes j
  have r := one_bin pos eq
  have s := one_bin pos eq.symm
  constructor
  · omega
  · omega
  · rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega
  · rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub];omega

theorem raw (pos : 0<D) (big : 0<B) (N : ℕ) :
    ∃ q a, Close B N D q a := by
  let f : Fin (B+1) → Fin B := fun x => ⟨B*(x.val*N%D)/D, by
    rw [Nat.div_lt_iff_lt_mul pos]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ pos) big⟩
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have eq : B*(x.val*N%D)/D=B*(y.val*N%D)/D := congrArg Fin.val e
  rcases lt_or_gt_of_ne (show x.val≠y.val from fun h => ne (Fin.ext h)) with gt|gt
  · exact ⟨_,_,close_pair pos gt (by omega) eq⟩
  exact ⟨_,_,close_pair pos gt (by omega) eq.symm⟩

theorem reduced (h : Close B N D q a) :
    ∃ u v, Close B N D u v ∧ u.Coprime v := by
  let g := q.gcd a
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ h.positive
  have cq : g*(q/g)=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ca : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have toll := Nat.le_mul_of_pos_left D gp
  refine ⟨q/g,a/g,?_,Nat.coprime_div_gcd_div_gcd gp⟩
  refine ⟨Nat.div_pos (Nat.le_of_dvd h.positive (Nat.gcd_dvd_left _ _)) gp,
    (Nat.div_le_self ..).trans h.fits,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ gp
    rw [mul_add,mul_left_comm g B,←mul_assoc g (q/g),cq,
        mul_left_comm g B,←mul_assoc g (a/g),ca]
    exact h.below.trans (Nat.add_le_add_left toll _)
  apply Nat.le_of_mul_le_mul_left _ gp
  rw [mul_add,mul_left_comm g B,←mul_assoc g (a/g),ca,
      mul_left_comm g B,←mul_assoc g (q/g),cq]
  exact h.above.trans (Nat.add_le_add_left toll _)

end Window.PowerGap
