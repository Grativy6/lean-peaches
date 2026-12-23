import Depend14
noncomputable section
namespace Fourteen
open Polynomial Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {A : Type} [CommRing A] [Allows A]

def qvec (x : ℤ) : E :=
  ⟨x^13-77*x^12+2821*x^11-62881*x^10+947947*x^9-10081071*x^8+77889383*x^7-435638203*x^6+1793239448*x^5-5043110072*x^4+11111159696*x^3-8346754416*x^2+30605906304*x+57424792320,
   x^12-77*x^11+2821*x^10-62881*x^9+947947*x^8-10081071*x^7+77889383*x^6-435638203*x^5+1793239448*x^4-5043110072*x^3+11111159696*x^2-8346754416*x+30605906304,
   x^11-77*x^10+2821*x^9-62881*x^8+947947*x^7-10081071*x^6+77889383*x^5-435638203*x^4+1793239448*x^3-5043110072*x^2+11111159696*x-8346754416,
   x^10-77*x^9+2821*x^8-62881*x^7+947947*x^6-10081071*x^5+77889383*x^4-435638203*x^3+1793239448*x^2-5043110072*x+11111159696,
   x^9-77*x^8+2821*x^7-62881*x^6+947947*x^5-10081071*x^4+77889383*x^3-435638203*x^2+1793239448*x-5043110072,
   x^8-77*x^7+2821*x^6-62881*x^5+947947*x^4-10081071*x^3+77889383*x^2-435638203*x+1793239448,
   x^7-77*x^6+2821*x^5-62881*x^4+947947*x^3-10081071*x^2+77889383*x-435638203,
   x^6-77*x^5+2821*x^4-62881*x^3+947947*x^2-10081071*x+77889383,
   x^5-77*x^4+2821*x^3-62881*x^2+947947*x-10081071,
   x^4-77*x^3+2821*x^2-62881*x+947947,
   x^3-77*x^2+2821*x-62881,
   x^2-77*x+2821,
   x-77,
   1⟩

omit [Allows A] in
theorem ev_q (n : ℤ) (z : A) : (qvec n).ev z = q (n:A) z := by
  unfold qvec q E.ev
  push_cast
  ring


def idVec : Poly := ![0,1,0,0,0,0,0,0,0,0,0,0,0,0]
theorem see_id (z : A) : see z idVec = z := by
  apply (Allows.unit (A:=A)).mul_right_inj.mp
  have e : num idVec = ⟨0,945,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by decide +kernel
  rw [unscale,e]
  simp [E.ev]

-- Ordinary integer polynomials can be evaluated in the same order.
theorem embed (w : RawPoly) :
    ∃ g : Poly, ∀ z : A, f z = 0 → see z g = aeval z w := by
  induction w using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hr
    exact ⟨u+v,fun z hz => by rw [see_add,hu z hz,hv z hz,map_add]⟩
  | monomial j a =>
    refine ⟨scale a (stepPower idVec j),?_⟩
    intro z hz
    have e (k : ℕ) : see z (stepPower idVec k) = z^k := by
      induction k with
      | zero => simp [stepPower,see_scalar]
      | succ k h => rw [stepPower,see_times z hz,h,see_id,pow_succ]
    rw [see_scale,e,←C_mul_X_pow_eq_monomial]
    simp

theorem lift_diff (m : ℕ) (n t : ℤ) (same : n ≡ t [ZMOD (m:ℤ)]) :
    ∃ h : Poly, ∀ z : A, f z=0 → q (n:A) z - q (t:A) z = (m:A) * see z h := by
  let P : RawPoly := q (C n) X - q (C t) X
  have dv : C (m:ℤ) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    let π := Int.castRingHom (ZMod m)
    have hn : π n = π t := (ZMod.intCast_eq_intCast_iff _ _ m).mpr same
    have eq : Polynomial.map π P = 0 := by
      change mapRingHom π P = 0
      have hc : mapRingHom π (C n) = mapRingHom π (C t) := by
        change Polynomial.map π (C n) = Polynomial.map π (C t)
        rw [map_C,map_C,hn]
      unfold P q
      simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hc,sub_self]
    change π (P.coeff j)=0
    rw [←coeff_map,eq,coeff_zero]
  obtain ⟨w,hw⟩ := dv
  obtain ⟨g,hg⟩ := embed (A:=A) w
  refine ⟨g,?_⟩
  intro z hz
  have e := congrArg (aeval z) hw
  rw [hg z hz]
  simpa [P,q,map_ofNat] using e

structure Patch where
  u : Poly
  v : Poly
  d : ℕ

def PairOK (p : Patch) (m : ℕ) : Prop :=
  (num p.u).mul (num p.v) = E.const (945^2 * (m:ℤ)*2^p.d)

instance (p : Patch) (m : ℕ) : Decidable (PairOK p m) := by unfold PairOK;infer_instance

def GoodPatch (p : Patch) (m : ℕ) (t : ℤ) (a b : Poly) : Prop :=
  PairOK p m ∧ E.scale (m:ℤ) (num a) = E.linear t (num p.u) ∧
    E.scale (m:ℤ) (num b) = (qvec t).mul (num p.v)

instance (p : Patch) (m : ℕ) (t : ℤ) (a b : Poly) :
    Decidable (GoodPatch p m t a b) := by unfold GoodPatch;infer_instance

theorem partners (p : Patch) (m : ℕ) (ok : PairOK p m) (z : A) (hz : f z = 0) :
    see z p.u * see z p.v = m * 2^p.d := by
  have e := congrArg (fun t => E.ev t z) ok
  simp only [E.ev_mul z hz,E.ev_const,← unscale] at e
  push_cast at e
  apply ((Allows.unit (A:=A)).pow 2).mul_right_inj.mp
  linear_combination e

def Cleared (m : ℕ) (F : A → A) : Prop := ∃ g : Poly, ∀ z : A, f z=0 → m * see z g = F z

theorem clear_u {p : Patch} {m : ℕ} {t : ℤ} {a b : Poly} (n : ℤ)
    (ok : GoodPatch p m t a b) (same : n ≡ t [ZMOD (m:ℤ)]) :
    Cleared m (fun z : A => (n-z)*see z p.u) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp same.symm
  refine ⟨a + scale k p.u,?_⟩
  intro z hz
  dsimp only
  have e := congrArg (fun x => E.ev x z) ok.2.1
  simp only [E.ev_scale,E.ev_linear z hz,← unscale] at e
  push_cast at e
  have nk := congrArg (fun u : ℤ => (u:A)) hk
  push_cast at nk
  rw [see_add,see_scale]
  apply (Allows.unit (A:=A)).mul_right_inj.mp
  linear_combination e - 945 * see z p.u * nk

theorem clear_v {p : Patch} {m : ℕ} {t : ℤ} {a b : Poly} (n : ℤ)
    (ok : GoodPatch p m t a b) (same : n ≡ t [ZMOD (m:ℤ)]) :
    Cleared m (fun z => q (n:A) z*see z p.v) := by
  obtain ⟨w,hw⟩ := lift_diff (A:=A) _ _ _ same
  refine ⟨b + times w p.v,?_⟩
  intro z hz
  dsimp only
  have e := congrArg (fun x => E.ev x z) ok.2.2
  simp only [E.ev_scale,E.ev_mul z hz,ev_q,← unscale] at e
  push_cast at e
  rw [see_add,see_times _ hz]
  apply (Allows.unit (A:=A)).mul_right_inj.mp
  linear_combination e - 945 * see z p.v * hw z hz

end Fourteen
