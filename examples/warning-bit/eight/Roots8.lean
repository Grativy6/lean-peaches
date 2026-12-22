import Independent8
noncomputable section
namespace Eight
open Polynomial Finset
set_option exponentiation.threshold 1024
def seed : I → ℤ := ![21378073882148280039559007041544,33161764310854518670323878461457,33682496863519526183335081832738,38499437416738378194788416055107,12372522244247691370115478761092,35400404791744783746642945777413,23674871657549049234631716791814,4654524869714476800075988139015]
def der (s : ℤ) := 8*s^7-140*s^6+1260*s^5-5320*s^4+15876*s^3-13020*s^2+31960*s^1+25584

theorem good_seeds : ∀ i : I, let s := seed i
    2^109 ∣ f s ∧ der s % 32 = 16 := by decide +kernel

theorem distinct : ∀ i j : I, seed i % 32 = seed j % 32 → i = j := by decide +kernel

def shift (s : ℤ) : Poly :=
   C (f s / 2^108) + C (der s / 16) * X +
   C ((28*s^6-420*s^5+3150*s^4-10640*s^3+23814*s^2-13020*s^1+15980)*2^100) * X^2 +
   C ((56*s^5-700*s^4+4200*s^3-10640*s^2+15876*s^1-4340)*2^204) * X^3 +
   C ((70*s^4-700*s^3+3150*s^2-5320*s^1+3969)*2^308) * X^4 +
   C ((56*s^3-420*s^2+1260*s^1-1064)*2^412) * X^5 +
   C ((28*s^2-140*s^1+210)*2^516) * X^6 +
   C ((8*s^1-20)*2^620) * X^7 +
   C ((1)*2^724) * X^8

set_option maxHeartbeats 800000 in
theorem shift_eq (s : ℤ) (a : 2^109 ∣ f s) (b : der s % 32 = 16) (z : D) :
    f ((s:D)+2^104*z) = 2^108 * aeval z (shift s) := by
  let u := f s/2^108
  let v := der s/16
  have eq : f (s:D) = 2^108*(u:D) := by
    have h1 : f s = 2^108*u := by unfold u; norm_num at a ⊢; omega
    unfold f at *
    exact_mod_cast h1
  have eq' : 8*(s:D)^7-140*(s:D)^6+1260*(s:D)^5-5320*(s:D)^4+15876*(s:D)^3-13020*(s:D)^2+31960*(s:D)^1+25584 = 16*(v:D) := by
    have h2 : der s = 16*v := by unfold v;omega
    unfold der at h2
    exact_mod_cast h2
  simp only [shift,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
  rw [show f s / 2^108 = u from rfl, show der s / 16 = v from rfl]
  push_cast
  unfold f at eq ⊢
  linear_combination eq + (2^104*z) * eq'

theorem root_exists (i : I) : ∃ x : D, f x = 0 ∧ rz 104 x = (seed i : ZMod (2^104)) := by
  let s := seed i
  have ha : 2^109 ∣ f s := (good_seeds i).1
  have hb : der s % 32 = 16 := (good_seeds i).2
  have norm : ‖aeval (0:D) (shift s)‖ < ‖aeval (0:D) (derivative (shift s))‖^2 := by
    have dn : ‖((der s / 16 : ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply (Int.prime_two.coprime_iff_not_dvd).mpr
      omega
    have cn : ‖((f s / 2^108:ℤ):D)‖ < 1 := by
      apply PadicInt.norm_intCast_lt_one_iff.mpr
      norm_num at ha ⊢
      omega
    have e : aeval (0:D) (derivative (shift s)) = ((der s / 16 : ℤ):D) := by simp [shift]
    rw [e,dn,one_pow]
    simpa [shift] using cn
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  refine ⟨(s:D)+2^104*z,by rw [shift_eq s ha hb,hz,mul_zero],?_⟩
  have a : rz 104 ((s:D)+2^104*z) = rz 104 (s:D) := by
    rw [equal_mod,add_sub_cancel_left]
    exact dvd_mul_right _ _
  simpa [s] using a

theorem padic_split : ∃ r : I → D,
    Split r ∧ ∀ i, rz 104 (r i) = (seed i : ZMod (2^104)) := by
  choose r spec using root_exists
  have inj : Function.Injective r := by
    intro i j e
    have h := (spec i).2.symm.trans ((congrArg (rz 104) e).trans (spec j).2)
    rw [ZMod.intCast_eq_intCast_iff] at h
    have w : seed i % 20282409603651670423947251286016 = seed j % 20282409603651670423947251286016 := h
    exact distinct i j (by omega)
  refine ⟨r,?_,fun i => (spec i).2⟩
  let F := p.map (algebraMap ℤ D)
  let G := ∏ i, (X-C (r i))
  have mf : F.Monic := p_monic.map _
  have mg : G.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have df : F.natDegree = 8 := (p_monic.natDegree_map _).trans p_deg
  have dg : G.natDegree = 8 := by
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

end Eight
