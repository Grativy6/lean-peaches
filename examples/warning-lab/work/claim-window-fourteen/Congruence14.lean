import PairTag14
import Mass14
noncomputable section
namespace Fourteen
open Polynomial Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {w s : D} {r : H → D}

theorem separate_val (frame : LocalFrame r w s) (U : Poly)
    (x : H → Dˣ) (v : H → ℕ) (d : ℕ)
    (hv : ∀ i, see (r i) U = (x i:D)*2^(v i)) (hd : N U = 2^d) :
    (see (tip w s) U).norm ≠ 0 ∧
    d = (see (tip w s) U).norm.valuation + ∑ i, v i := by
  have e := pair_norm frame U
  rw [hd] at e
  push_cast at e
  simp only [hv,prod_mul_distrib,prod_pow_eq_pow_sum] at e
  let a := (see (tip w s) U).norm
  have ne : a ≠ 0 := by
    intro h
    apply pow_ne_zero d irr2.ne_zero
    exact e.trans (by rw [show (see (tip w s) U).norm = 0 from h,zero_mul])
  refine ⟨ne,?_⟩
  let u := PadicInt.unitCoeff ne
  have ht : (see (tip w s) U).norm = (u:D)*2^a.valuation := by
    simpa [u,a] using PadicInt.unitCoeff_spec ne
  have eq : ((1:Dˣ):D) * 2^d =
      ((u*(∏ i, x i):Dˣ):D) * 2^(a.valuation + ∑ i, v i) := by
    rw [Units.val_one,one_mul,e,ht,pow_add,Units.val_mul]
    rw [mul_mul_mul_comm]
    rfl
  exact IsDiscreteValuationRing.unit_mul_pow_congr_pow irr2 irr2 _ _ _ _ eq

theorem paired_scale (z : Pair w) (m : ℕ) (v : Poly) :
    see z (scale (m:ℤ) v) = (m:D) • see z v := by
  rw [see_scale,Algebra.smul_def,map_natCast,Int.cast_natCast]

def gram (X Y : Pair w) (t : D) := (X + t • Y).norm

theorem see_gram (frame : LocalFrame r w s) (U V : Poly)
    (x y : H → Dˣ) (v : H → ℕ)
    (hx : ∀ i, see (r i) U = (x i:D)*2^(v i))
    (hy : ∀ i, see (r i) V = (y i:D)*2^(v i)) (m : ℕ) :
    (N (U + scale (m:ℤ) V) : D) =
      gram (see (tip w s) U) (see (tip w s) V) m *
      (∏ i, ((x i:D)+m*(y i:D))) * 2^(∑ i, v i) := by
  rw [pair_norm frame,see_add,paired_scale]
  have f (i : H) : see (r i) (U+scale (m:ℤ) V) =
      ((x i:D)+(m:D)*(y i:D))*2^(v i) := by
    rw [see_add,see_scale,hx,hy,Int.cast_natCast];ring
  simp only [f,prod_mul_distrib,prod_pow_eq_pow_sum,gram,mul_assoc]

theorem gram_reduce (hw : rz 2 w = 3) (X Y : Pair w)
    (hX : X.norm ≠ 0) (hY : Y.norm ≠ 0)
    (d : ℕ) (a : X.norm.valuation = d) (b : Y.norm.valuation = d) (m : ℕ) :
    gram X Y m = gram (corePair X) (corePair Y) m * 2^(2*(d/2)) := by
  have u := pair_split hw X hX
  have v := pair_split hw Y hY
  rw [a] at u
  rw [b] at v
  unfold gram
  conv_lhs => rw [u,v,smul_comm (m:D),←smul_add,QuadraticAlgebra.norm_smul,smul_eq_mul]
  rw [Nat.mul_comm 2,pow_mul,mul_comm]

theorem congr_norm (frame : LocalFrame r w s) (U V : Poly)
    (x y : H → Dˣ) (v : H → ℕ) (d : ℕ)
    (hx : ∀ i, see (r i) U = (x i:D)*2^(v i))
    (hy : ∀ i, see (r i) V = (y i:D)*2^(v i))
    (hu : N U = 2^d) (hv : N V = 2^d)
    (tags : ∀ i, rz 96 (x i:D) = rz 96 (y i:D))
    (pair : pair_tag (see (tip w s) U) = pair_tag (see (tip w s) V)) (m : ℕ) :
    (2:ℤ)^(d+95) ∣ N (U+scale (m:ℤ) V) - (1+(m:ℤ))^14*N V := by
  let X := see (tip w s) U
  let Y := see (tip w s) V
  obtain ⟨nx,dx⟩ := separate_val frame U x v d hx hu
  obtain ⟨ny,dy⟩ := separate_val frame V y v d hy hv
  let t := X.norm.valuation
  have ty : Y.norm.valuation = t := Nat.add_right_cancel (dy.symm.trans dx)
  let A := gram (corePair X) (corePair Y) m * ∏ i, ((x i:D)+m*(y i:D))
  let B := ((1+(m:D)) • corePair Y).norm * ∏ i, ((1+(m:D))*(y i:D))
  have eq : rz 96 A = rz 96 B := by
    unfold A B gram
    rw [map_mul,map_mul,pair_tag_eq X Y pair m,map_prod,map_prod]
    congr 1
    exact prod_congr rfl fun i _ => by simp [tags,add_mul]
  let k := 2*(t/2)+(∑ i, v i)
  have f1 : (N (U+scale (m:ℤ) V) : D) = A*2^k := by
    rw [see_gram frame U V x y v hx hy m,gram_reduce frame.residue X Y nx ny t rfl ty]
    unfold A k
    rw [pow_add];ring
  have f2 : (1+(m:D))^14 * (N V : D) = B*2^k := by
    rw [pair_norm frame]
    have eY := pair_split frame.residue Y ny
    rw [ty] at eY
    change (1+(m:D))^14 * (Y.norm * _) = _
    rw [eY,QuadraticAlgebra.norm_smul,smul_eq_mul]
    unfold B k
    rw [QuadraticAlgebra.norm_smul,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]
    simp only [hy,prod_mul_distrib,prod_pow_eq_pow_sum,H,Fintype.card_fin]
    rw [pow_add,Nat.mul_comm 2,pow_mul]
    ring
  have e := (PadicInt.pow_p_dvd_int_iff (p:=2) (d+95)
      (N (U+scale (m:ℤ) V) - (1+(m:ℤ))^14*N V)).mp
  norm_num only [Nat.cast_ofNat] at e
  apply e
  push_cast
  rw [f1,f2,←sub_mul]
  have dv := equal_mod.mp eq
  have le : d+95 ≤ 96+k := by
    change d = t + ∑ i, v i at dx
    unfold k;omega
  exact (pow_dvd_pow _ le).trans (by rw [pow_add];exact mul_dvd_mul_right dv _)

end Fourteen
