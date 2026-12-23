import Thin
import NoEarly
noncomputable section
namespace Window.Witness
open Polynomial Window.K Window.Warning Window.FiniteHits Window.Slots Window.Settling Window.Roots

-- Require ten zeros for every unit of floor log2. The first two rows
-- qualify trivially at floor log zero. Keep them out of the report.
def strong (x : ℕ) := 16<x ∧ Plenty 16 10 x

set_option exponentiation.threshold 1200000 in
theorem late {x : ℕ} (h : strong x) : 1048572 ≤ x.log2 := by
  have p := h.1
  have w : 4≤x.log2 := (Nat.le_log2 (by omega : x≠0)).mpr (by omega)
  by_contra! short
  have hi : early x := (Nat.log2_lt (by omega : x≠0)).mp short
  have v := tight_all _ _ hi h.2
  omega

theorem agree {x y : ℕ} (hx : strong x) (hy : strong y) (xy : x<y) (eq : x%16=y%16) :
    (2:ℤ)^(10*x.log2) ∣ (y:ℤ)-x ∧ 10*x.log2≤y.log2 := by
  have px := hx.1
  have le := (Nat.le_log2 (by omega : y≠0)).mpr
    ((Nat.log2_self_le (by omega : x≠0)).trans xy.le)
  have lo : 2^(10*x.log2) ∣ ways y 16 := dvd_trans
    (Nat.pow_dvd_pow _ (Nat.mul_le_mul_left _ le)) hy.2
  have same := (shared_low (m:=4) eq hx.2 lo).of_dvd
    (Nat.pow_dvd_pow _ (Nat.le_add_left (10*x.log2) 4))
  have dv := (Nat.modEq_iff_dvd' xy.le).mp same
  constructor
  · rw [Nat.modEq_iff_dvd] at same
    exact_mod_cast same
  · exact (Nat.le_log2 (by omega : y≠0)).mpr
      ((Nat.le_of_dvd (by omega : 0<y-x) dv).trans (Nat.sub_le _ _))

theorem against {x y j H d m : ℕ} {A B : ℤ[X]} (hx : strong x) (hy : strong y)
    (near : (2:ℤ)^(10*x.log2) ∣ (y:ℤ)-x)
    (p : Box A d (2^H)) (q : Box B d (2^H)) (diag : Diagonal (cleared 16) m A B)
    (ne : (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ) ≠ 0)
    (left : d*(x.log2+3)+H+(y.log2+1)+1 ≤ 10*y.log2)
    (right : d*(x.log2+3)+H+(y.log2+1)+1 ≤ (10*x.log2)*(m-j)) : False := by
  let b := d*(x.log2+3)+H+(y.log2+1)+1
  have hi : (2:ℤ)^b ∣ (cleared 16).eval (y:ℤ) := by
    rw [cleared_at]
    apply dvd_mul_of_dvd_right
    have dv := dvd_trans (Nat.pow_dvd_pow 2 left) hy.2
    exact_mod_cast dv
  have low := absolute_floor ne (binary_divides diag x y j _ _ hi near right)
  have top := value_size p q x y j (lt_trans (by decide) hx.1)
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)).not_ge (low.trans top)

-- Any fixed degree can use this sharper survivor when the first
-- position exceeds the Wronskian bound.
theorem first_order {x y d m H : ℕ} {A B : ℤ[X]} (large : wrBits d H + 2≤x.log2)
    (p : Box A d (2^H)) (q : Box B d (2^H)) (diag : Diagonal (cleared 16) m A B)
    (ne : A≠0 ∨ B≠0) (sm : d<15*m) :
    ∃ j≤1, (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ) ≠ 0 := by
  obtain ⟨R,size,zeros⟩ := binary_roots 4
  have w := wr_ne zeros diag ne p.deg q.deg (by rw [size];exact sm)
  have no : (wr A B).eval (x:ℤ) ≠ 0 := by
    by_cases pos : 0<(wr A B).natDegree
    · have le : 2*d ≤ 2^(wrBits d H) := by
        apply Nat.lt_two_pow_self.le.trans
        apply Nat.pow_le_pow_right (by decide)
        have a : d≤samples d := by rw [sample_eq];omega
        unfold wrBits
        omega
      have px : x≠0 := by intro e;rw [e] at large;change _≤0 at large;omega
      have maxd : (wr A B).natDegree≤2*d :=
        (wr_degree _ _).trans (by rw [two_mul];exact Nat.add_le_add p.deg q.deg)
      have r := far_larger pos maxd le ((Nat.le_log2 px).mp large) (wr_size p q)
      exact Int.natAbs_pos.mp ((Nat.zero_le _).trans_lt r)
    · have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (by omega :
        (wr A B).natDegree≤0))
      intro zero
      rw [e,eval_C] at zero
      exact w (e.trans (by rw [zero,map_zero]))
  by_contra! h
  have zero := h 0 (by decide)
  have one := h 1 le_rfl
  rw [hasseDeriv_zero'] at zero
  rw [hasseDeriv_one'] at one
  apply no
  rw [←wr_translate _ _ (y:ℤ),wr,eval_sub,eval_mul,eval_mul,one,zero,zero_mul,zero_mul,sub_self]

end Window.Witness
