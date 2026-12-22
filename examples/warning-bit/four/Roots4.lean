import Independent
noncomputable section
namespace Four
open Polynomial Finset
def seed : I → ℤ := ![53467076,433247241,401540690,185486819]
def der (s : ℤ) := 4*s^3-6*s^2+22*s+14
def shift (s : ℤ) : Poly :=
   C (f s / 2^29) + C (der s / 2) * X +
   C ((6*s^2 - 6*s + 11)*2^27) * X^2 +
   C ((4*s-2)*2^55) * X^3 + C (2^83) * X^4

theorem good_seeds : ∀ i : I, let s := seed i
    s%4=i.val ∧ 2^30 ∣ f s ∧ der s %4=2 := by decide +kernel

theorem shift_eq (s : ℤ) (a : 2^30 ∣ f s) (b : der s % 4 = 2) (z : D) :
    f ((s:D)+2^28*z) = 2^29 * aeval z (shift s) := by
  obtain ⟨c,hc⟩ : ∃ c : ℤ, f s=2^29*c := dvd_trans (pow_dvd_pow (2:ℤ) (by decide : 29≤30)) a
  have h : f s / 2^29=c := by rw [hc, Int.mul_ediv_cancel_left _ (by norm_num)]
  have g : der s = 2*(der s / 2) := by omega
  have eq : f (s:D) = 2^29*(c:D) := by
    unfold f at *
    exact_mod_cast hc
  let v := der s / 2
  have eq' : (4*(s:D)^3-6*(s:D)^2+22*(s:D)+14)=2*(v:D) := by
    change der s = 2*v at g
    unfold der at g
    exact_mod_cast g
  simp only [shift,h,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
  change _ = 2^29 * ((c:D) + (v:D)*z + _ + _ + _)
  push_cast
  unfold f at *
  linear_combination eq + (2^28*z) * eq'

theorem root_exists (i : I) : ∃ x : D, f x = 0 ∧ rz 28 x = (seed i : ZMod (2^28)) := by
  let s := seed i
  have ha : 2^30 ∣ f s := (good_seeds i).2.1
  have hb : der s % 4 = 2 := (good_seeds i).2.2
  have norm : ‖aeval (0:D) (shift s)‖ < ‖aeval (0:D) (derivative (shift s))‖^2 := by
    have dn : ‖((der s / 2 : ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply (Int.prime_two.coprime_iff_not_dvd).mpr
      omega
    have cn : ‖((f s / 2^29:ℤ):D)‖ < 1 := by
      apply PadicInt.norm_intCast_lt_one_iff.mpr
      norm_num at ha ⊢
      omega
    have e : aeval (0:D) (derivative (shift s)) = ((der s / 2 : ℤ):D) := by
      simp [shift]
    rw [e,dn,one_pow]
    simpa [shift] using cn
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  refine ⟨(s:D)+2^28*z,by rw [shift_eq s ha hb,hz,mul_zero],?_⟩
  have a : rz 28 ((s:D)+2^28*z) = rz 28 (s:D) := by
    rw [equal_mod,add_sub_cancel_left]
    exact dvd_mul_right _ _
  simpa [s] using a

theorem padic_split : ∃ r : I → D,
    Split r ∧ ∀ i, rz 28 (r i) = (seed i : ZMod (2^28)) := by
  choose r spec using root_exists
  have inj : Function.Injective r := by
    intro i j e
    have h := (spec i).2.symm.trans ((congrArg (rz 28) e).trans (spec j).2)
    rw [ZMod.intCast_eq_intCast_iff] at h
    have w : seed i % 268435456 = seed j % 268435456 := h
    have a := (good_seeds i).1
    have b := (good_seeds j).1
    exact Fin.ext (by omega)
  refine ⟨r,?_,fun i => (spec i).2⟩
  let F := p.map (algebraMap ℤ D)
  let G := ∏ i, (X-C (r i))
  have mf : F.Monic := p_monic.map _
  have mg : G.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have df : F.natDegree = 4 := (p_monic.natDegree_map _).trans p_deg
  have dg : G.natDegree = 4 := by
    unfold G
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [I]
  change F = G
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
  · intro i
    rw [eval_sub,show eval (r i) F = 0 by
      unfold F; rw [eval_map,← aeval_def,p_at]; exact (spec i).1]
    unfold G
    rw [eval_prod,prod_eq_zero (mem_univ i) (by simp),sub_zero]
  · rw [Fintype.card_fin]
    by_cases e : F-G=0
    · simp [e]
    have h := degree_sub_lt_left (p:=F) (q:=G) (by
      rw [degree_eq_natDegree mf.ne_zero,degree_eq_natDegree mg.ne_zero,df,dg]) mf.ne_zero
        (mf.trans mg.symm)
    rw [degree_eq_natDegree e,degree_eq_natDegree mf.ne_zero,df] at h
    exact_mod_cast h

end Four
