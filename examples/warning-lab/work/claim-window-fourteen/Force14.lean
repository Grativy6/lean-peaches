import Size14
import Congruence14

noncomputable section
namespace Fourteen
open Polynomial Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def pairPoly {w : D} (a b : Pair w) : D[X] :=
  (C a.re + X*C b.re)^2 - C w*(C a.im + X*C b.im)^2

theorem eval_pairPoly {w : D} (a b : Pair w) (t : D) :
    eval t (pairPoly a b) = gram a b t := by
  simp only [gram,pairPoly,eval_sub,eval_add,eval_C,eval_pow,eval_mul,eval_X,
    QuadraticAlgebra.norm_def,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul]
  ring

-- The extra quadratic contributes exactly two degrees. Its roots
-- need never be divided by or placed individually in the table.
theorem interpolate {w : D} (a b : Pair w) (x y : H → Dˣ) (c d : D) (nd : d ≠ 0)
    (h : ∀ m : ℕ, m ≤ 14 →
      gram a b m * (∏ i, ((x i:D) + (m:D)*(y i:D))) * c = (1+(m:D))^14 * d) :
    x = y := by
  let L : D[X] := ∏ i, (C (x i:D) + X * C (y i:D))
  let F : D[X] := pairPoly a b * L * C c
  let G : D[X] := (1+X)^14 * C d
  have ld : L.natDegree ≤ 12 := by
    apply le_trans (natDegree_prod_le _ _)
    apply le_trans (b:=∑ _i : H, (1:ℕ))
    · apply sum_le_sum; intro i _; compute_degree!
    · simp [H]
  have pd : (pairPoly a b).natDegree ≤ 2 := by unfold pairPoly;compute_degree!
  have eq : F = G := by
    apply eq_of_natDegree_lt_card_of_eval_eq F G (f:=fun m : Fin 15 => (m.val:D))
    · intro i j e
      exact Fin.ext (Nat.cast_injective e)
    · intro i
      simp only [F,L,G,eval_prod,eval_add,eval_C,eval_mul,eval_X,eval_one,eval_pow,eval_pairPoly]
      exact h i.val (by omega)
    · rw [Fintype.card_fin,max_lt_iff]
      constructor
      · have z : (pairPoly a b * L).natDegree ≤ (pairPoly a b).natDegree + L.natDegree := natDegree_mul_le
        have u : (pairPoly a b*L*C c).natDegree ≤ (pairPoly a b*L).natDegree + (C c).natDegree := natDegree_mul_le
        rw [natDegree_C] at u
        unfold F
        omega
      · unfold G;compute_degree!
  funext j
  let t : D := -(x j:D)*((y j)⁻¹:Dˣ)
  have root : eval t F = 0 := by
    have v : eval t L = 0 := by
      unfold L
      rw [eval_prod]
      apply prod_eq_zero (mem_univ j)
      rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
      simp [t,mul_assoc]
    unfold F
    rw [eval_mul,eval_mul,v,mul_zero,zero_mul]
  rw [eq] at root
  unfold G at root
  rw [eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X] at root
  replace root : 1+t=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp root).resolve_right nd)
  have tq : (1+t)*(y j:D)=0 := by rw [root,zero_mul]
  apply Units.ext
  simp [t,add_mul,mul_assoc] at tq
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using tq : (y j:D) - (x j:D) = 0)).symm

theorem force_norm {r : H → D} {a₀ z : D} (hr : LocalFrame r a₀ z)
    (a b c w t q l : ℂ) (h : Split (pairList a b c w t q l))
    (U V : Poly) (x y : H → Dˣ) (s : H → ℕ)
    (hx : ∀ i, see (r i) U = (x i:D)*2^(s i))
    (hy : ∀ i, see (r i) V = (y i:D)*2^(s i))
    (tags : ∀ i, rz 96 (x i:D) = rz 96 (y i:D))
    (pt : pair_tag (see (tip a₀ z) U) = pair_tag (see (tip a₀ z) V))
    (d : ℕ) (hu : N U = 2^d) (hv : N V = 2^d)
    (cut : ⌊Real.logb 2 ‖see a U‖⌋ = ⌊Real.logb 2 ‖see a V‖⌋)
    (cut' : ⌊Real.logb 2 ‖see b U‖⌋ = ⌊Real.logb 2 ‖see b V‖⌋)
    (cut'' : ⌊Real.logb 2 ‖see c U‖⌋ = ⌊Real.logb 2 ‖see c V‖⌋)
    (cut3 : ⌊Real.logb 2 ‖see w U‖⌋ = ⌊Real.logb 2 ‖see w V‖⌋)
    (cut4 : ⌊Real.logb 2 ‖see t U‖⌋ = ⌊Real.logb 2 ‖see t V‖⌋)
    (cut5 : ⌊Real.logb 2 ‖see q U‖⌋ = ⌊Real.logb 2 ‖see q V‖⌋) :
    x = y := by
  have nz : (N V:D) ≠ 0 := by rw [hv];push_cast;exact pow_ne_zero d irr2.ne_zero
  apply interpolate (see (tip a₀ z) U) (see (tip a₀ z) V) x y (2^(∑ i, s i)) _ nz
  intro m hm
  let F := U+scale (m:ℤ) V
  have div : (2:ℤ)^(d+95) ∣ N F-(1+(m:ℤ))^14*N V := congr_norm hr U V x y s d hx hy hu hv tags pt m
  have small : |((N F-(1+(m:ℤ))^14*N V : ℤ):ℝ)| < ((2:ℤ)^(d+95):ℤ) := by
    rw [hv]
    push_cast
    have bound : |(N F:ℝ)| ≤ 308549209196654470906527744*2^d := arch_estimate _ _ _ _ _ _ _ _ _ h d hu hv cut cut' cut'' cut3 cut4 cut5 m hm
    have aux : (1+(m:ℝ))^14 ≤ 29192926025390625 :=
      (pow_le_pow_left₀ (by positivity) (show 1+(m:ℝ) ≤ 15 by exact_mod_cast (by omega : 1+m≤15)) 14).trans (by norm_num)
    rw [pow_add]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+(m:ℝ))^14 * 2^d)]
    linarith [mul_le_mul_of_nonneg_right aux (by positivity : 0≤(2:ℝ)^d),
       (by positivity : 0<(2:ℝ)^d)]
  have equality : N F = (1+(m:ℤ))^14*N V := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div
    rw [← Nat.cast_lt (α:=ℝ)]
    have conv (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [conv,conv,abs_of_pos (by positivity : (0:ℝ)<↑((2:ℤ)^(d+95)))]
    exact small
  have e := congrArg (fun z : ℤ => (z:D)) equality
  change (N F : D) = _ at e
  push_cast at e
  exact (see_gram hr U V x y s hx hy m).symm.trans e

end Fourteen
