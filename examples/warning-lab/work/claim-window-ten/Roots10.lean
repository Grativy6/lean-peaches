import Independent10
noncomputable section
namespace Ten
open Polynomial Finset
set_option exponentiation.threshold 1024
def seed : I → ℤ := ![151759407663123752126462651399,515838048955749110737988163592,185036188883894560781970180105,152738648091342367520747707402,126890548273155438423017783317,939431708129496072291179232451,67462038935187799592892599034,96878224205824687759134999302,474646103418149466569754023812,141532933957592897564434871717]
def divi : I → ℤ := ![32,32,64,256,256,32,256,64,32,256]
def der (s : ℤ) := 10*s^9-315*s^8+4800*s^7-40530*s^6+220878*s^5-702975*s^4+1632200*s^3-1146180*s^2+2737872*s^1+2342880

theorem good_seeds : ∀ i : I, let s := seed i; let k := divi i
    2^105 ∣ f s ∧ (k = 32 ∨ k = 64 ∨ k = 256) ∧
    der s % (2*k) = k := by decide +kernel

theorem distinct : ∀ i j : I, seed i % 512 = seed j % 512 → i = j := by decide +kernel

def shift (s k : ℤ) : RawPoly :=
   C (f s / (2^96*k)) + C (der s / k) * X +
   C ((45*s^8-1260*s^7+16800*s^6-121590*s^5+552195*s^4-1405950*s^3+2448300*s^2-1146180*s^1+1368936)*2^88*(256/k)) * X^2 +
   C ((120*s^7-2940*s^6+33600*s^5-202650*s^4+736260*s^3-1405950*s^2+1632200*s^1-382060)*2^184*(256/k)) * X^3 +
   C ((210*s^6-4410*s^5+42000*s^4-202650*s^3+552195*s^2-702975*s^1+408050)*2^280*(256/k)) * X^4 +
   C ((252*s^5-4410*s^4+33600*s^3-121590*s^2+220878*s^1-140595)*2^376*(256/k)) * X^5 +
   C ((210*s^4-2940*s^3+16800*s^2-40530*s^1+36813)*2^472*(256/k)) * X^6 +
   C ((120*s^3-1260*s^2+4800*s^1-5790)*2^568*(256/k)) * X^7 +
   C ((45*s^2-315*s^1+600)*2^664*(256/k)) * X^8 +
   C ((10*s^1-35)*2^760*(256/k)) * X^9 +
   C ((1)*2^856*(256/k)) * X^10

set_option maxHeartbeats 1000000 in
theorem shift_eq (s k : ℤ) (a : 2^105 ∣ f s) (b : der s % (2*k) = k)
    (hk : k=32 ∨ k=64 ∨ k=256) (z : D) :
    f ((s:D)+2^96*z) = 2^96*k * aeval z (shift s k) := by
  have h1 : f s = 2^96*k*(f s / (2^96*k)) := by rcases hk with rfl|rfl|rfl <;> norm_num at a ⊢ <;> omega
  have h2 : der s = k*(der s/k) := by rcases hk with rfl|rfl|rfl <;> norm_num at b ⊢ <;> omega
  have h3 : (256:ℤ)=k*(256/k) := by rcases hk with rfl|rfl|rfl <;> decide
  let u := f s/(2^96*k)
  let v := der s/k
  let w := 256/k
  have eq : f (s:D) = 2^96*(k:D)*(u:D) := by
    change f s = 2^96*k*u at h1
    unfold f at *
    exact_mod_cast h1
  have eq' : 10*(s:D)^9-315*(s:D)^8+4800*(s:D)^7-40530*(s:D)^6+220878*(s:D)^5-702975*(s:D)^4+1632200*(s:D)^3-1146180*(s:D)^2+2737872*(s:D)^1+2342880 = (k:D)*(v:D) := by
    change der s = k*v at h2
    unfold der at h2
    exact_mod_cast h2
  have eq'' : (256:D) = (k:D)*(w:D) := by exact_mod_cast (show (256:ℤ) = k*w from h3)
  simp only [shift,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
  rw [show f s / (2^96*k) = u from rfl, show der s / k = v from rfl, show 256 / k = w from rfl]
  push_cast
  unfold f
  unfold f at eq
  linear_combination eq + (2^96*z) * eq' +
    (2^96 * ((45*(s:D)^8-1260*(s:D)^7+16800*(s:D)^6-121590*(s:D)^5+552195*(s:D)^4-1405950*(s:D)^3+2448300*(s:D)^2-1146180*(s:D)^1+1368936)*2^88*z^2 +
    (120*(s:D)^7-2940*(s:D)^6+33600*(s:D)^5-202650*(s:D)^4+736260*(s:D)^3-1405950*(s:D)^2+1632200*(s:D)^1-382060)*2^184*z^3 +
    (210*(s:D)^6-4410*(s:D)^5+42000*(s:D)^4-202650*(s:D)^3+552195*(s:D)^2-702975*(s:D)^1+408050)*2^280*z^4 +
    (252*(s:D)^5-4410*(s:D)^4+33600*(s:D)^3-121590*(s:D)^2+220878*(s:D)^1-140595)*2^376*z^5 +
    (210*(s:D)^4-2940*(s:D)^3+16800*(s:D)^2-40530*(s:D)^1+36813)*2^472*z^6 +
    (120*(s:D)^3-1260*(s:D)^2+4800*(s:D)^1-5790)*2^568*z^7 +
    (45*(s:D)^2-315*(s:D)^1+600)*2^664*z^8 +
    (10*(s:D)^1-35)*2^760*z^9 +
    (1)*2^856*z^10)) * eq''

theorem root_exists (i : I) : ∃ x : D, f x = 0 ∧ rz 96 x = (seed i : ZMod (2^96)) := by
  let s := seed i
  let k := divi i
  have ha : 2^105 ∣ f s := (good_seeds i).1
  have hk : k=32 ∨ k=64 ∨ k=256 := (good_seeds i).2.1
  have hb : der s % (2*k) = k := (good_seeds i).2.2
  have norm : ‖aeval (0:D) (shift s k)‖ < ‖aeval (0:D) (derivative (shift s k))‖^2 := by
    have dn : ‖((der s / k : ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply (Int.prime_two.coprime_iff_not_dvd).mpr
      rcases hk with e|e|e <;> rw [e] at hb ⊢ <;> norm_num at hb ⊢ <;> omega
    have cn : ‖((f s / (2^96*k):ℤ):D)‖ < 1 := by
      apply PadicInt.norm_intCast_lt_one_iff.mpr
      rcases hk with e|e|e <;> rw [e] <;> norm_num at ha ⊢ <;> omega
    have e : aeval (0:D) (derivative (shift s k)) = ((der s / k : ℤ):D) := by simp [shift]
    rw [e,dn,one_pow]
    simpa [shift] using cn
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  refine ⟨(s:D)+2^96*z,by rw [shift_eq s k ha hb hk,hz,mul_zero],?_⟩
  have a : rz 96 ((s:D)+2^96*z) = rz 96 (s:D) := by
    rw [equal_mod,add_sub_cancel_left]
    exact dvd_mul_right _ _
  simpa [s] using a

theorem padic_split : ∃ r : I → D,
    Split r ∧ ∀ i, rz 96 (r i) = (seed i : ZMod (2^96)) := by
  choose r spec using root_exists
  have inj : Function.Injective r := by
    intro i j e
    have h := (spec i).2.symm.trans ((congrArg (rz 96) e).trans (spec j).2)
    rw [ZMod.intCast_eq_intCast_iff] at h
    have w : seed i % 79228162514264337593543950336 = seed j % 79228162514264337593543950336 := h
    exact distinct i j (by omega)
  refine ⟨r,?_,fun i => (spec i).2⟩
  let F := p.map (algebraMap ℤ D)
  let G := ∏ i, (X-C (r i))
  have mf : F.Monic := p_monic.map _
  have mg : G.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have df : F.natDegree = 10 := (p_monic.natDegree_map _).trans p_deg
  have dg : G.natDegree = 10 := by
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

end Ten
