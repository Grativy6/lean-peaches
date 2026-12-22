import Arithmetic8
noncomputable section
namespace Eight
open Polynomial
open E

structure Patch where
  u : E
  v : E
  d : ℕ

def PairOK (p : Patch) (m : ℤ) : Prop := p.u.mul p.v = const (m * 2^p.d)
instance (p : Patch) (m : ℤ) : Decidable (PairOK p m) := by unfold PairOK;infer_instance
def GoodPatch (p : Patch) (m t : ℤ) : Prop :=
  PairOK p m ∧ scale m ((linear t p.u).divide m) = linear t p.u ∧ (p.v.ev t:ℤ)%m = 0
instance (p : Patch) (m t : ℤ) : Decidable (GoodPatch p m t) := by unfold GoodPatch;infer_instance

theorem partners (p : Patch) (m : ℤ) (ok : PairOK p m) (z : D) (hz : f z=0) :
    aeval z p.u.poly * aeval z p.v.poly = m * 2^p.d := by
  unfold PairOK at ok
  rw [at_poly,at_poly,←ev_mul _ hz,ok,ev_const]
  push_cast
  rfl

def slope {S : Type} [CommRing S] (w : E) (t z : S) : S :=
    w.b*(z^0*t^0)+
    w.c*(z^0*t^1+z^1*t^0)+
    w.d*(z^0*t^2+z^1*t^1+z^2*t^0)+
    w.e*(z^0*t^3+z^1*t^2+z^2*t^1+z^3*t^0)+
    w.f*(z^0*t^4+z^1*t^3+z^2*t^2+z^3*t^1+z^4*t^0)+
    w.g*(z^0*t^5+z^1*t^4+z^2*t^3+z^3*t^2+z^4*t^1+z^5*t^0)+
    w.h*(z^0*t^6+z^1*t^5+z^2*t^4+z^3*t^3+z^4*t^2+z^5*t^1+z^6*t^0)

theorem slope_eq (w : E) (t : ℤ) (z : D) :
    w.ev z = ((w.ev t:ℤ):D) + (z-t)*slope w (t:D) z := by
  unfold E.ev slope
  push_cast
  ring

-- Divisibility in the integer polynomial order, tested at all roots.
def Cleared (m : ℤ) (F : D → D) : Prop :=
  ∃ g : Poly, ∀ z : D, f z=0 → m * aeval z g = F z

theorem clear_u (p : Patch) (m t n : ℤ) (ok : GoodPatch p m t)
    (same : n ≡ t [ZMOD m]) :
    Cleared m (fun z => (n-z)*aeval z p.u.poly) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp same.symm
  refine ⟨((linear t p.u).divide m).poly + C k * p.u.poly,?_⟩
  intro z hz
  dsimp only
  have cert := congrArg (fun x => E.ev x z) ok.2.1
  simp only [ev_scale,ev_linear z hz] at cert
  have eq : (n:D)-t=m*k := by exact_mod_cast hk
  rw [map_add,map_mul,at_poly,at_poly,aeval_C]
  simp only [algebraMap_int_eq,Int.coe_castRingHom]
  linear_combination cert - p.u.ev z * eq

theorem clear_v (p : Patch) (m t n : ℤ) (ok : GoodPatch p m t)
    (same : n ≡ t [ZMOD m]) (div : m ∣ f n) :
    Cleared m (fun z => q (n:D) z * aeval z p.v.poly) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp same.symm
  obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero ok.2.2
  obtain ⟨b,hb⟩ := div
  let T := slope p.v (C t) X
  refine ⟨q (C n) X * (C a + C k*T) - C b*T,?_⟩
  intro z hz
  dsimp only
  have nt : (n:D)-t=m*k := by exact_mod_cast hk
  have va : ((p.v.ev t:ℤ):D) = m*a := by exact_mod_cast ha
  have fb : f (n:D) = m*b := by unfold f at *; exact_mod_cast hb
  have rel := diff (n:D) z
  rw [hz,sub_zero,fb] at rel
  have atq : aeval z (q (C n) X) = q (n:D) z := by simp [q,map_ofNat]
  have att : aeval z T = slope p.v (t:D) z := by simp [T,slope]
  rw [map_sub,map_mul,map_add,map_mul,map_mul,atq,att,at_poly,slope_eq p.v t z,va]
  simp only [aeval_C,algebraMap_int_eq,Int.coe_castRingHom]
  linear_combination slope p.v (t:D) z * rel - q (n:D) z * slope p.v (t:D) z * nt

end Eight
