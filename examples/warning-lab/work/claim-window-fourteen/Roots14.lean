import Reach14

noncomputable section
namespace Fourteen
open Polynomial Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 65536

def rz (i : ℕ) := PadicInt.toZModPow (p:=2) i

theorem rz_dvd {x : D} {k : ℕ} : rz k x = 0 ↔ (2:D)^k ∣ x := by
  rw [← RingHom.mem_ker]
  unfold rz
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  norm_num

theorem equal_mod {x y : D} {k : ℕ} :
    rz k x = rz k y ↔ (2:D)^k ∣ (x-y) := by
  rw [← rz_dvd,map_sub,sub_eq_zero]


abbrev seed := Window.Warning.seed4110
theorem good_seeds : ∀ i : H, let s := seed i; let k := divi i
    2^4110 ∣ f s ∧ der s % (2*k) = k := by decide +kernel

theorem distinct : ∀ i j : H, seed i % 8192 = seed j % 8192 → i = j := by decide +kernel

def shift (s k : ℤ) : RawPoly :=
   C (f s / (2^4097*k)) + C (der s / k) * X +
   C ((91*s^12-6006*s^11+186186*s^10-3458455*s^9+42657615*s^8-362918556*s^7+2180902724*s^6-9148402263*s^5+26898591720*s^4-50431100720*s^3+66666958176*s^2-25040263248*s+30605906304)*2^4085*(4096/k)) * X^2 +
   C ((364*s^11-22022*s^10+620620*s^9-10375365*s^8+113753640*s^7-846809964*s^6+4361805448*s^5-15247337105*s^4+35864788960*s^3-50431100720*s^2+44444638784*s-8346754416)*2^8182*(4096/k)) * X^3 +
   C ((1001*s^10-55055*s^9+1396395*s^8-20750730*s^7+199068870*s^6-1270214946*s^5+5452256810*s^4-15247337105*s^3+26898591720*s^2-25215550360*s+11111159696)*2^12279*(4096/k)) * X^4 +
   C ((2002*s^9-99099*s^8+2234232*s^7-29051022*s^6+238882644*s^5-1270214946*s^4+4361805448*s^3-9148402263*s^2+10759436688*s-5043110072)*2^16376*(4096/k)) * X^5 +
   C ((3003*s^8-132132*s^7+2606604*s^6-29051022*s^5+199068870*s^4-846809964*s^3+2180902724*s^2-3049467421*s+1793239448)*2^20473*(4096/k)) * X^6 +
   C ((3432*s^7-132132*s^6+2234232*s^5-20750730*s^4+113753640*s^3-362918556*s^2+623115064*s-435638203)*2^24570*(4096/k)) * X^7 +
   C ((3003*s^6-99099*s^5+1396395*s^4-10375365*s^3+42657615*s^2-90729639*s+77889383)*2^28667*(4096/k)) * X^8 +
   C ((2002*s^5-55055*s^4+620620*s^3-3458455*s^2+9479470*s-10081071)*2^32764*(4096/k)) * X^9 +
   C ((1001*s^4-22022*s^3+186186*s^2-691691*s+947947)*2^36861*(4096/k)) * X^10 +
   C ((364*s^3-6006*s^2+33852*s-62881)*2^40958*(4096/k)) * X^11 +
   C ((91*s^2-1001*s+2821)*2^45055*(4096/k)) * X^12 +
   C ((14*s-77)*2^49152*(4096/k)) * X^13 +
   C ((1)*2^53249*(4096/k)) * X^14

set_option maxHeartbeats 5000000 in
theorem shift_eq (s k : ℤ) (a : 2^4110 ∣ f s) (b : der s % (2*k) = k)
    (hk : k=256 ∨ k=512 ∨ k=1024 ∨ k=2048 ∨ k=4096) (z : D) :
    f ((s:D)+2^4097*z) = 2^4097*k * aeval z (shift s k) := by
  have h1 : f s = 2^4097*k*(f s / (2^4097*k)) := by rcases hk with rfl|rfl|rfl|rfl|rfl <;> norm_num at a ⊢ <;> omega
  have h2 : der s = k*(der s/k) := by rcases hk with rfl|rfl|rfl|rfl|rfl <;> norm_num at b ⊢ <;> omega
  have h3 : (4096:ℤ)=k*(4096/k) := by rcases hk with rfl|rfl|rfl|rfl|rfl <;> decide
  let u := f s/(2^4097*k)
  let v := der s/k
  let w := 4096/k
  have eq : f (s:D) = 2^4097*(k:D)*(u:D) := by
    change f s = 2^4097*k*u at h1
    unfold f at *
    exact_mod_cast h1
  have eq' : 14*(s:D)^13-1001*(s:D)^12+33852*(s:D)^11-691691*(s:D)^10+9479470*(s:D)^9-90729639*(s:D)^8+623115064*(s:D)^7-3049467421*(s:D)^6+10759436688*(s:D)^5-25215550360*(s:D)^4+44444638784*(s:D)^3-25040263248*(s:D)^2+61211812608*(s:D)+57424792320 = (k:D)*(v:D) := by
    change der s = k*v at h2
    unfold der at h2
    exact_mod_cast h2
  have eq'' : (4096:D) = (k:D)*(w:D) := by exact_mod_cast (show (4096:ℤ) = k*w from h3)
  simp only [shift,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
  rw [show f s / (2^4097*k) = u from rfl, show der s / k = v from rfl, show 4096 / k = w from rfl]
  push_cast
  unfold f
  unfold f at eq
  linear_combination eq + (2^4097*z) * eq' +
    (2^4097 * ((91*(s:D)^12-6006*(s:D)^11+186186*(s:D)^10-3458455*(s:D)^9+42657615*(s:D)^8-362918556*(s:D)^7+2180902724*(s:D)^6-9148402263*(s:D)^5+26898591720*(s:D)^4-50431100720*(s:D)^3+66666958176*(s:D)^2-25040263248*(s:D)+30605906304)*2^4085*z^2 +
    (364*(s:D)^11-22022*(s:D)^10+620620*(s:D)^9-10375365*(s:D)^8+113753640*(s:D)^7-846809964*(s:D)^6+4361805448*(s:D)^5-15247337105*(s:D)^4+35864788960*(s:D)^3-50431100720*(s:D)^2+44444638784*(s:D)-8346754416)*2^8182*z^3 +
    (1001*(s:D)^10-55055*(s:D)^9+1396395*(s:D)^8-20750730*(s:D)^7+199068870*(s:D)^6-1270214946*(s:D)^5+5452256810*(s:D)^4-15247337105*(s:D)^3+26898591720*(s:D)^2-25215550360*(s:D)+11111159696)*2^12279*z^4 +
    (2002*(s:D)^9-99099*(s:D)^8+2234232*(s:D)^7-29051022*(s:D)^6+238882644*(s:D)^5-1270214946*(s:D)^4+4361805448*(s:D)^3-9148402263*(s:D)^2+10759436688*(s:D)-5043110072)*2^16376*z^5 +
    (3003*(s:D)^8-132132*(s:D)^7+2606604*(s:D)^6-29051022*(s:D)^5+199068870*(s:D)^4-846809964*(s:D)^3+2180902724*(s:D)^2-3049467421*(s:D)+1793239448)*2^20473*z^6 +
    (3432*(s:D)^7-132132*(s:D)^6+2234232*(s:D)^5-20750730*(s:D)^4+113753640*(s:D)^3-362918556*(s:D)^2+623115064*(s:D)-435638203)*2^24570*z^7 +
    (3003*(s:D)^6-99099*(s:D)^5+1396395*(s:D)^4-10375365*(s:D)^3+42657615*(s:D)^2-90729639*(s:D)+77889383)*2^28667*z^8 +
    (2002*(s:D)^5-55055*(s:D)^4+620620*(s:D)^3-3458455*(s:D)^2+9479470*(s:D)-10081071)*2^32764*z^9 +
    (1001*(s:D)^4-22022*(s:D)^3+186186*(s:D)^2-691691*(s:D)+947947)*2^36861*z^10 +
    (364*(s:D)^3-6006*(s:D)^2+33852*(s:D)-62881)*2^40958*z^11 +
    (91*(s:D)^2-1001*(s:D)+2821)*2^45055*z^12 +
    (14*(s:D)-77)*2^49152*z^13 +
    (1)*2^53249*z^14)) * eq''

theorem root_exists (i : H) : ∃ x : D, f x = 0 ∧ rz 4097 x = (seed i : ZMod (2^4097)) := by
  let s := seed i
  let k := divi i
  have ha : 2^4110 ∣ f s := (good_seeds i).1
  have hk : k=256 ∨ k=512 ∨ k=1024 ∨ k=2048 ∨ k=4096 := divi_ok i
  have hb : der s % (2*k) = k := (good_seeds i).2
  have norm : ‖aeval (0:D) (shift s k)‖ < ‖aeval (0:D) (derivative (shift s k))‖^2 := by
    have dn : ‖((der s / k : ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply (Int.prime_two.coprime_iff_not_dvd).mpr
      rcases hk with e|e|e|e|e <;> rw [e] at hb ⊢ <;> norm_num at hb ⊢ <;> omega
    have cn : ‖((f s / (2^4097*k):ℤ):D)‖ < 1 := by
      apply PadicInt.norm_intCast_lt_one_iff.mpr
      rcases hk with e|e|e|e|e <;> rw [e] <;> norm_num at ha ⊢ <;> omega
    have e : aeval (0:D) (derivative (shift s k)) = ((der s / k : ℤ):D) := by simp [shift]
    rw [e,dn,one_pow]
    simpa [shift] using cn
  obtain ⟨z,hz,_⟩ := hensels_lemma norm
  refine ⟨(s:D)+2^4097*z,by rw [shift_eq s k ha hb hk,hz,mul_zero],?_⟩
  have a : rz 4097 ((s:D)+2^4097*z) = rz 4097 (s:D) := by
    rw [equal_mod,add_sub_cancel_left]
    exact dvd_mul_right _ _
  simpa [s] using a

theorem ordinary_roots : ∃ r : H → D, Function.Injective r ∧
    (∀ i, f (r i) = 0) ∧ ∀ i, rz 4097 (r i) = (seed i : ZMod (2^4097)) := by
  choose r spec using root_exists
  refine ⟨r,?_,fun i => (spec i).1,fun i => (spec i).2⟩
  intro i j e
  have h := (spec i).2.symm.trans ((congrArg (rz 4097) e).trans (spec j).2)
  rw [ZMod.intCast_eq_intCast_iff] at h
  have w : seed i % (2:ℤ)^4097 = seed j % (2:ℤ)^4097 := by simpa [Int.ModEq] using h
  apply distinct
  have dv : (8192:ℤ) ∣ 2^4097 := by decide
  rw [←Int.emod_emod_of_dvd (seed i) dv,w,Int.emod_emod_of_dvd _ dv]

end Fourteen
