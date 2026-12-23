import Independent12
noncomputable section
namespace Twelve
open Polynomial Finset
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
def seed : I → ℤ := ![51496769056546982878411641314760222045081323997022831379196352117098392077388425224906823200343367077028063924021559121691655,141870219913281402741780948670445896445268021847351789885270324908077650461087248614335201112250986905517246353037436756461576,68881965958618113830937775622750747873063547149217674252077909043739696474366995883302716987350230172886045125714500864525321,250411387035268338486215637674291702703438228643986136533977779989843171053614962580633627379638629163716819102585738445787146,201295442963387836223566833334988469410411362236254057514207134775510632299501490278372911498948790540915978133908109702209547,141462921554280117896036626029437544347526728205505663427868681645943837037346720276546264576941035039580933619154449613799436,133315680809167751414099053530464081604372926471650968903861489884221341489426120622395036740615040475207959030135953310089241,132300061515699930299582073831407316990158136729080432462624983511271398822661243578124772677846779538969959818893817043997731,591686019300524986163669649836865238739790550248331618827888026042188164525718090191053104948491397009004690215596892389420100,407068764042508445045950810249304908303429186865777723490703339209522039112085773826157276943870839733212109943839334660232306,99692953847163594848738374547781758661880389678668398478862723991430063590945972605798561956934528978358532828222512305945861,1165124374209625326804816952485289836797011574704272547580863086686111264185771046943342459428110633785268667473009290303630854]
def divi : I → ℤ := ![128,128,512,256,256,256,512,256,256,256,128,128]
def der (s : ℤ) := 12*s^11-594*s^10+13970*s^9-193050*s^8+1750584*s^7-10559934*s^6+44245146*s^5-117755550*s^4+232826704*s^3-144920952*s^2+347399424*s^1+312888960

theorem good_seeds : ∀ i : I, let s := seed i; let k := divi i
    2^426 ∣ f s ∧ (k = 128 ∨ k = 256 ∨ k = 512) ∧
    der s % (2*k) = k := by decide +kernel

theorem distinct : ∀ i j : I, seed i % 1024 = seed j % 1024 → i = j := by decide +kernel

def shift (s k : ℤ) : RawPoly :=
   C (f s / (2^416*k)) + C (der s / k) * X +
   C ((66*s^10-2970*s^9+62865*s^8-772200*s^7+6127044*s^6-31679802*s^5+110612865*s^4-235511100*s^3+349240056*s^2-144920952*s^1+173699712)*2^407*(512/k)) * X^2 +
   C ((220*s^9-8910*s^8+167640*s^7-1801800*s^6+12254088*s^5-52799670*s^4+147483820*s^3-235511100*s^2+232826704*s^1-48306984)*2^823*(512/k)) * X^3 +
   C ((495*s^8-17820*s^7+293370*s^6-2702700*s^5+15317610*s^4-52799670*s^3+110612865*s^2-117755550*s^1+58206676)*2^1239*(512/k)) * X^4 +
   C ((792*s^7-24948*s^6+352044*s^5-2702700*s^4+12254088*s^3-31679802*s^2+44245146*s^1-23551110)*2^1655*(512/k)) * X^5 +
   C ((924*s^6-24948*s^5+293370*s^4-1801800*s^3+6127044*s^2-10559934*s^1+7374191)*2^2071*(512/k)) * X^6 +
   C ((792*s^5-17820*s^4+167640*s^3-772200*s^2+1750584*s^1-1508562)*2^2487*(512/k)) * X^7 +
   C ((495*s^4-8910*s^3+62865*s^2-193050*s^1+218823)*2^2903*(512/k)) * X^8 +
   C ((220*s^3-2970*s^2+13970*s^1-21450)*2^3319*(512/k)) * X^9 +
   C ((66*s^2-594*s^1+1397)*2^3735*(512/k)) * X^10 +
   C ((12*s^1-54)*2^4151*(512/k)) * X^11 +
   C ((1)*2^4567*(512/k)) * X^12

set_option maxHeartbeats 5000000 in
theorem shift_eq (s k : ℤ) (a : 2^426 ∣ f s) (b : der s % (2*k) = k)
    (hk : k=128 ∨ k=256 ∨ k=512) (z : D) :
    f ((s:D)+2^416*z) = 2^416*k * aeval z (shift s k) := by
  have h1 : f s = 2^416*k*(f s / (2^416*k)) := by rcases hk with rfl|rfl|rfl <;> norm_num at a ⊢ <;> omega
  have h2 : der s = k*(der s/k) := by rcases hk with rfl|rfl|rfl <;> norm_num at b ⊢ <;> omega
  have h3 : (512:ℤ)=k*(512/k) := by rcases hk with rfl|rfl|rfl <;> decide
  let u := f s/(2^416*k)
  let v := der s/k
  let w := 512/k
  have eq : f (s:D) = 2^416*(k:D)*(u:D) := by
    change f s = 2^416*k*u at h1
    unfold f at *
    exact_mod_cast h1
  have eq' : 12*(s:D)^11-594*(s:D)^10+13970*(s:D)^9-193050*(s:D)^8+1750584*(s:D)^7-10559934*(s:D)^6+44245146*(s:D)^5-117755550*(s:D)^4+232826704*(s:D)^3-144920952*(s:D)^2+347399424*(s:D)^1+312888960 = (k:D)*(v:D) := by
    change der s = k*v at h2
    unfold der at h2
    exact_mod_cast h2
  have eq'' : (512:D) = (k:D)*(w:D) := by exact_mod_cast (show (512:ℤ) = k*w from h3)
  simp only [shift,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
  rw [show f s / (2^416*k) = u from rfl, show der s / k = v from rfl, show 512 / k = w from rfl]
  push_cast
  unfold f
  unfold f at eq
  linear_combination eq + (2^416*z) * eq' +
    (2^416 * ((66*(s:D)^10-2970*(s:D)^9+62865*(s:D)^8-772200*(s:D)^7+6127044*(s:D)^6-31679802*(s:D)^5+110612865*(s:D)^4-235511100*(s:D)^3+349240056*(s:D)^2-144920952*(s:D)^1+173699712)*2^407*z^2 +
    (220*(s:D)^9-8910*(s:D)^8+167640*(s:D)^7-1801800*(s:D)^6+12254088*(s:D)^5-52799670*(s:D)^4+147483820*(s:D)^3-235511100*(s:D)^2+232826704*(s:D)^1-48306984)*2^823*z^3 +
    (495*(s:D)^8-17820*(s:D)^7+293370*(s:D)^6-2702700*(s:D)^5+15317610*(s:D)^4-52799670*(s:D)^3+110612865*(s:D)^2-117755550*(s:D)^1+58206676)*2^1239*z^4 +
    (792*(s:D)^7-24948*(s:D)^6+352044*(s:D)^5-2702700*(s:D)^4+12254088*(s:D)^3-31679802*(s:D)^2+44245146*(s:D)^1-23551110)*2^1655*z^5 +
    (924*(s:D)^6-24948*(s:D)^5+293370*(s:D)^4-1801800*(s:D)^3+6127044*(s:D)^2-10559934*(s:D)^1+7374191)*2^2071*z^6 +
    (792*(s:D)^5-17820*(s:D)^4+167640*(s:D)^3-772200*(s:D)^2+1750584*(s:D)^1-1508562)*2^2487*z^7 +
    (495*(s:D)^4-8910*(s:D)^3+62865*(s:D)^2-193050*(s:D)^1+218823)*2^2903*z^8 +
    (220*(s:D)^3-2970*(s:D)^2+13970*(s:D)^1-21450)*2^3319*z^9 +
    (66*(s:D)^2-594*(s:D)^1+1397)*2^3735*z^10 +
    (12*(s:D)^1-54)*2^4151*z^11 +
    (1)*2^4567*z^12)) * eq''

theorem root_exists (i : I) : ∃ x : D, f x = 0 ∧ rz 416 x = (seed i : ZMod (2^416)) := by
  let s := seed i
  let k := divi i
  have ha : 2^426 ∣ f s := (good_seeds i).1
  have hk : k=128 ∨ k=256 ∨ k=512 := (good_seeds i).2.1
  have hb : der s % (2*k) = k := (good_seeds i).2.2
  have norm : ‖aeval (0:D) (shift s k)‖ < ‖aeval (0:D) (derivative (shift s k))‖^2 := by
    have dn : ‖((der s / k : ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply (Int.prime_two.coprime_iff_not_dvd).mpr
      rcases hk with e|e|e <;> rw [e] at hb ⊢ <;> norm_num at hb ⊢ <;> omega
    have cn : ‖((f s / (2^416*k):ℤ):D)‖ < 1 := by
      apply PadicInt.norm_intCast_lt_one_iff.mpr
      rcases hk with e|e|e <;> rw [e] <;> norm_num at ha ⊢ <;> omega
    have e : aeval (0:D) (derivative (shift s k)) = ((der s / k : ℤ):D) := by simp [shift]
    rw [e,dn,one_pow]
    simpa [shift] using cn
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  refine ⟨(s:D)+2^416*z,by rw [shift_eq s k ha hb hk,hz,mul_zero],?_⟩
  have a : rz 416 ((s:D)+2^416*z) = rz 416 (s:D) := by
    rw [equal_mod,add_sub_cancel_left]
    exact dvd_mul_right _ _
  simpa [s] using a

theorem padic_split : ∃ r : I → D,
    Split r ∧ ∀ i, rz 416 (r i) = (seed i : ZMod (2^416)) := by
  choose r spec using root_exists
  have inj : Function.Injective r := by
    intro i j e
    have h := (spec i).2.symm.trans ((congrArg (rz 416) e).trans (spec j).2)
    rw [ZMod.intCast_eq_intCast_iff] at h
    have w : seed i % 169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889536 = seed j % 169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889536 := h
    exact distinct i j (by omega)
  refine ⟨r,?_,fun i => (spec i).2⟩
  let F := p.map (algebraMap ℤ D)
  let G := ∏ i, (X-C (r i))
  have mf : F.Monic := p_monic.map _
  have mg : G.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have df : F.natDegree = 12 := (p_monic.natDegree_map _).trans p_deg
  have dg : G.natDegree = 12 := by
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

end Twelve
