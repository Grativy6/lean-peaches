import Independent6
noncomputable section
namespace Six
open Polynomial Finset
set_option exponentiation.threshold 1024
def seed : I → ℤ := ![74471139223719895903907,4814578220499744863812,26869253029942328522533,35823613063739436015494,21102066971853376951402,139150804393902511419405]
def divi : I → ℤ := ![4,4,16,8,8,16]
def der (s : ℤ) := 6*s^5-45*s^4+220*s^3-225*s^2+608*s+444

theorem good_seeds : ∀ i : I, let s := seed i; let k := divi i
    2^77 ∣ f s ∧ (k = 4 ∨ k = 8 ∨ k = 16) ∧
    der s % (2*k) = k := by decide +kernel

theorem distinct : ∀ i j : I, seed i % 32 = seed j % 32 → i = j := by decide +kernel

def shift (s k : ℤ) : Poly :=
   C (f s / (2^72*k)) + C (der s / k) * X +
   C ((15*s^4-90*s^3+330*s^2-225*s+304)*2^68*(16/k)) * X^2 +
   C ((20*s^3-90*s^2+220*s-75)*2^140*(16/k)) * X^3 +
   C ((15*s^2-45*s+55)*2^212*(16/k)) * X^4 +
   C ((6*s-9)*2^284*(16/k)) * X^5 + C (2^356*(16/k)) * X^6

theorem shift_eq (s k : ℤ) (a : 2^77 ∣ f s) (b : der s % (2*k) = k)
    (hk : k=4 ∨ k=8 ∨ k=16) (z : D) :
    f ((s:D)+2^72*z) = 2^72*k * aeval z (shift s k) := by
  have h1 : f s = 2^72*k*(f s / (2^72*k)) := by rcases hk with rfl|rfl|rfl <;> norm_num at a ⊢ <;> omega
  have h2 : der s = k*(der s/k) := by rcases hk with rfl|rfl|rfl <;> norm_num at b ⊢ <;> omega
  have h3 : (16:ℤ)=k*(16/k) := by rcases hk with rfl|rfl|rfl <;> decide
  let u := f s/(2^72*k)
  let v := der s/k
  let w := 16/k
  have eq : f (s:D) = 2^72*(k:D)*(u:D) := by
    change f s = 2^72*k*u at h1
    unfold f at *
    exact_mod_cast h1
  have eq' : 6*(s:D)^5-45*(s:D)^4+220*(s:D)^3-225*(s:D)^2+608*(s:D)+444=(k:D)*(v:D) := by
    change der s = k*v at h2
    unfold der at h2
    exact_mod_cast h2
  have eq'' : (16:D) = (k:D)*(w:D) := by exact_mod_cast (show (16:ℤ) = k*w from h3)
  simp only [shift,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
  rw [show f s / (2^72*k) = u from rfl, show der s / k = v from rfl, show 16 / k = w from rfl]
  push_cast
  unfold f
  unfold f at eq
  linear_combination eq + (2^72*z) * eq' +
    (2^72 * ((15*(s:D)^4-90*(s:D)^3+330*(s:D)^2-225*(s:D)+304)*2^68*z^2 +
    (20*(s:D)^3-90*(s:D)^2+220*(s:D)-75)*2^140*z^3 +
    (15*(s:D)^2-45*(s:D)+55)*2^212*z^4 + (6*(s:D)-9)*2^284*z^5 + 2^356*z^6)) * eq''

theorem root_exists (i : I) : ∃ x : D, f x = 0 ∧ rz 72 x = (seed i : ZMod (2^72)) := by
  let s := seed i
  let k := divi i
  have ha : 2^77 ∣ f s := (good_seeds i).1
  have hk : k=4 ∨ k=8 ∨ k=16 := (good_seeds i).2.1
  have hb : der s % (2*k) = k := (good_seeds i).2.2
  have norm : ‖aeval (0:D) (shift s k)‖ < ‖aeval (0:D) (derivative (shift s k))‖^2 := by
    have dn : ‖((der s / k : ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply (Int.prime_two.coprime_iff_not_dvd).mpr
      rcases hk with e|e|e <;> rw [e] at hb ⊢ <;> norm_num at hb ⊢ <;> omega
    have cn : ‖((f s / (2^72*k):ℤ):D)‖ < 1 := by
      apply PadicInt.norm_intCast_lt_one_iff.mpr
      rcases hk with e|e|e <;> rw [e] <;> norm_num at ha ⊢ <;> omega
    have e : aeval (0:D) (derivative (shift s k)) = ((der s / k : ℤ):D) := by simp [shift]
    rw [e,dn,one_pow]
    simpa [shift] using cn
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  refine ⟨(s:D)+2^72*z,by rw [shift_eq s k ha hb hk,hz,mul_zero],?_⟩
  have a : rz 72 ((s:D)+2^72*z) = rz 72 (s:D) := by
    rw [equal_mod,add_sub_cancel_left]
    exact dvd_mul_right _ _
  simpa [s] using a

theorem padic_split : ∃ r : I → D,
    Split r ∧ ∀ i, rz 72 (r i) = (seed i : ZMod (2^72)) := by
  choose r spec using root_exists
  have inj : Function.Injective r := by
    intro i j e
    have h := (spec i).2.symm.trans ((congrArg (rz 72) e).trans (spec j).2)
    rw [ZMod.intCast_eq_intCast_iff] at h
    have w : seed i % 4722366482869645213696 = seed j % 4722366482869645213696 := h
    exact distinct i j (by omega)
  refine ⟨r,?_,fun i => (spec i).2⟩
  let F := p.map (algebraMap ℤ D)
  let G := ∏ i, (X-C (r i))
  have mf : F.Monic := p_monic.map _
  have mg : G.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have df : F.natDegree = 6 := (p_monic.natDegree_map _).trans p_deg
  have dg : G.natDegree = 6 := by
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

end Six
