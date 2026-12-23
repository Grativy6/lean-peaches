import Matches12
noncomputable section
namespace Twelve
open Polynomial Finset

def idVec : Poly := ![0,1,0,0,0,0,0,0,0,0,0,0]
theorem see_id (z : D) : see z idVec = z := by
  apply mul_left_cancel₀ (show (135:D) ≠ 0 by norm_num)
  have e : num idVec = ⟨0,135,0,0,0,0,0,0,0,0,0,0⟩ := by decide +kernel
  rw [unscale,e]
  simp [E.ev]

-- Ordinary integer polynomials can be evaluated in the same order.
theorem embed (w : RawPoly) :
    ∃ g : Poly, ∀ z : D, f z = 0 → see z g = aeval z w := by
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
    ∃ h : Poly, ∀ z : D, f z=0 → q (n:D) z - q (t:D) z = (m:D) * see z h := by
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
  obtain ⟨g,hg⟩ := embed w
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
  (num p.u).mul (num p.v) = E.const (135^2 * (m:ℤ)*2^p.d)

instance (p : Patch) (m : ℕ) : Decidable (PairOK p m) := by unfold PairOK;infer_instance

def GoodPatch (p : Patch) (m : ℕ) (t : ℤ) (a b : Poly) : Prop :=
  PairOK p m ∧ E.scale (m:ℤ) (num a) = E.linear t (num p.u) ∧
    E.scale (m:ℤ) (num b) = (qvec t).mul (num p.v)

instance (p : Patch) (m : ℕ) (t : ℤ) (a b : Poly) :
    Decidable (GoodPatch p m t a b) := by unfold GoodPatch;infer_instance

theorem partners (p : Patch) (m : ℕ) (ok : PairOK p m) (z : D) (hz : f z = 0) :
    see z p.u * see z p.v = m * 2^p.d := by
  have e := congrArg (fun t => E.ev t z) ok
  simp only [E.ev_mul z hz,E.ev_const,← unscale] at e
  push_cast at e
  apply mul_left_cancel₀ (show (135:D)^2 ≠ 0 by norm_num)
  linear_combination e

def Cleared (m : ℕ) (F : D → D) : Prop := ∃ g : Poly, ∀ z : D, f z=0 → m * see z g = F z

theorem clear_u {p : Patch} {m : ℕ} {t : ℤ} {a b : Poly} (n : ℤ)
    (ok : GoodPatch p m t a b) (same : n ≡ t [ZMOD (m:ℤ)]) :
    Cleared m (fun z => (n-z)*see z p.u) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp same.symm
  refine ⟨a + scale k p.u,?_⟩
  intro z hz
  dsimp only
  have e := congrArg (fun x => E.ev x z) ok.2.1
  simp only [E.ev_scale,E.ev_linear z hz,← unscale] at e
  push_cast at e
  have nk : (n:D)-t=m*k := by exact_mod_cast hk
  rw [see_add,see_scale]
  apply mul_left_cancel₀ (show (135:D) ≠ 0 by norm_num)
  linear_combination e - 135 * see z p.u * nk

theorem clear_v {p : Patch} {m : ℕ} {t : ℤ} {a b : Poly} (n : ℤ)
    (ok : GoodPatch p m t a b) (same : n ≡ t [ZMOD (m:ℤ)]) :
    Cleared m (fun z => q (n:D) z*see z p.v) := by
  obtain ⟨w,hw⟩ := lift_diff _ _ _ same
  refine ⟨b + times w p.v,?_⟩
  intro z hz
  dsimp only
  have e := congrArg (fun x => E.ev x z) ok.2.2
  simp only [E.ev_scale,E.ev_mul z hz,ev_q,← unscale] at e
  push_cast at e
  rw [see_add,see_times _ hz]
  apply mul_left_cancel₀ (show (135:D) ≠ 0 by norm_num)
  linear_combination e - 135 * see z p.v * hw z hz

end Twelve
