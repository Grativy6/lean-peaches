import Size12

noncomputable section
namespace Twelve
open Polynomial Finset

-- The norms coincide at thirteen test values. Interpolation recovers
-- all twelve normalized local factors, including their pairing.
theorem interpolate (x y : I → Dˣ)
    (h : ∀ m : ℕ, m ≤ 12 →
      (∏ i, ((x i:D) + (m:D)*(y i:D))) = (1+(m:D))^12 * ∏ i,(y i:D)) :
    x = y := by
  let F : D[X] := ∏ i, (C (x i:D) + X * C (y i:D))
  let G : D[X] := (1+X)^12 * C (∏ i, (y i:D))
  have eq : F = G := by
    apply eq_of_natDegree_lt_card_of_eval_eq F G (f:=fun m : Fin 13 => (m.val:D))
    · intro i j e
      exact Fin.ext (Nat.cast_injective e)
    · intro i
      simp only [F,G,eval_prod,eval_add,eval_C,eval_mul,eval_X,eval_one,eval_pow]
      exact h i.val (by omega)
    · rw [Fintype.card_fin,max_lt_iff]
      constructor
      · apply lt_of_le_of_lt (natDegree_prod_le _ _)
        apply lt_of_le_of_lt (b:=∑ _i : I, (1:ℕ))
        · apply sum_le_sum; intro i _; compute_degree!
        · simp [I]
      · unfold G;compute_degree!
  funext j
  let t : D := -(x j:D)*((y j)⁻¹:Dˣ)
  have root : eval t F = 0 := by
    unfold F
    rw [eval_prod]
    apply prod_eq_zero (mem_univ j)
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
    simp [t,mul_assoc]
  rw [eq] at root
  have nz : (∏ i,(y i:D)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (y i).ne_zero)
  unfold G at root
  rw [eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X] at root
  replace root : 1+t=0 := eq_zero_of_pow_eq_zero ( (mul_eq_zero.mp root).resolve_right nz)
  have tq : (1+t)*(y j:D)=0 := by rw [root,zero_mul]
  apply Units.ext
  simp [t,add_mul,mul_assoc] at tq
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using tq : (y j:D) - (x j:D) = 0)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem force_norm (r : I → D) (hr : Split r) (a b c w t q : ℂ) (h : Split (pairList a b c w t q))
    (U V : Poly) (x y : I → Dˣ) (s : I → ℕ)
    (hx : ∀ i, see (r i) U = (x i:D)*2^(s i))
    (hy : ∀ i, see (r i) V = (y i:D)*2^(s i))
    (tags : ∀ i, rz 68 (x i:D) = rz 68 (y i:D))
    (pu : Pure U) (pv : Pure V)
    (cut : ⌊Real.logb 2 ‖see a U‖⌋ = ⌊Real.logb 2 ‖see a V‖⌋)
    (cut' : ⌊Real.logb 2 ‖see b U‖⌋ = ⌊Real.logb 2 ‖see b V‖⌋)
    (cut'' : ⌊Real.logb 2 ‖see c U‖⌋ = ⌊Real.logb 2 ‖see c V‖⌋)
    (cut3 : ⌊Real.logb 2 ‖see w U‖⌋ = ⌊Real.logb 2 ‖see w V‖⌋)
    (cut4 : ⌊Real.logb 2 ‖see t U‖⌋ = ⌊Real.logb 2 ‖see t V‖⌋) :
    x = y := by
  let d := ∑ i,s i
  have hu : N U = 2^d := val_norm _ hr U pu x s hx
  have hv : N V = 2^d := val_norm _ hr V pv y s hy
  apply interpolate
  intro m hm
  let F := U+scale (m:ℤ) V
  have div : (2:ℤ)^(d+68) ∣ N F-(1+(m:ℤ))^12*N V := congr_norm r hr U V x y s hx hy tags m
  have small : |((N F-(1+(m:ℤ))^12*N V : ℤ):ℝ)| < ((2:ℤ)^(d+68):ℤ) := by
    rw [hv]
    push_cast
    have bound : |(N F:ℝ)| ≤ 52654090776777588736*2^d := arch_estimate _ _ _ _ _ _ _ _ h d hu hv cut cut' cut'' cut3 cut4 m hm
    have aux : (1+(m:ℝ))^12 ≤ 23298085122481 :=
      (pow_le_pow_left₀ (by positivity) (show 1+(m:ℝ) ≤ 13 by exact_mod_cast (by omega : 1+m≤13)) 12).trans (by norm_num)
    rw [pow_add]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+(m:ℝ))^12 * 2^d)]
    linarith [mul_le_mul_of_nonneg_right aux (by positivity : 0≤(2:ℝ)^d),
       (by positivity : 0<(2:ℝ)^d)]
  have equality : N F = (1+(m:ℤ))^12*N V := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div
    rw [← Nat.cast_lt (α:=ℝ)]
    have conv (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [conv,conv,abs_of_pos (by positivity : (0:ℝ)<↑((2:ℤ)^(d+68)))]
    exact small
  have e := congrArg (fun z : ℤ => (z:D)) equality
  change (N F : D) = _ at e
  push_cast at e
  rw [prod_at r hr,prod_at r hr] at e
  have ff (i : I) : see (r i) F = ((x i:D)+(m:D)*(y i:D)) * 2^(s i) := by
    unfold F
    rw [see_add,see_scale,hx,hy];simp;ring
  simp only [ff,hy,prod_mul_distrib,← mul_assoc] at e
  exact mul_right_cancel₀ (show (∏ i, (2:D)^(s i)) ≠ 0 from
    prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by norm_num))) e

end Twelve
