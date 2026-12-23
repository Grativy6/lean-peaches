import Base14

namespace Fourteen
open Polynomial

-- Divided differences control the loss in lifting a low-bit match.
def der (s : ℤ) := 14*s^13-1001*s^12+33852*s^11-691691*s^10+9479470*s^9-90729639*s^8+623115064*s^7-3049467421*s^6+10759436688*s^5-25215550360*s^4+44444638784*s^3-25040263248*s^2+61211812608*s+57424792320
def q {R : Type} [CommRing R] (x y : R) : R :=
  (x^13-77*x^12+2821*x^11-62881*x^10+947947*x^9-10081071*x^8+77889383*x^7-435638203*x^6+1793239448*x^5-5043110072*x^4+11111159696*x^3-8346754416*x^2+30605906304*x+57424792320)*y^0 +
  (x^12-77*x^11+2821*x^10-62881*x^9+947947*x^8-10081071*x^7+77889383*x^6-435638203*x^5+1793239448*x^4-5043110072*x^3+11111159696*x^2-8346754416*x+30605906304)*y^1 +
  (x^11-77*x^10+2821*x^9-62881*x^8+947947*x^7-10081071*x^6+77889383*x^5-435638203*x^4+1793239448*x^3-5043110072*x^2+11111159696*x-8346754416)*y^2 +
  (x^10-77*x^9+2821*x^8-62881*x^7+947947*x^6-10081071*x^5+77889383*x^4-435638203*x^3+1793239448*x^2-5043110072*x+11111159696)*y^3 +
  (x^9-77*x^8+2821*x^7-62881*x^6+947947*x^5-10081071*x^4+77889383*x^3-435638203*x^2+1793239448*x-5043110072)*y^4 +
  (x^8-77*x^7+2821*x^6-62881*x^5+947947*x^4-10081071*x^3+77889383*x^2-435638203*x+1793239448)*y^5 +
  (x^7-77*x^6+2821*x^5-62881*x^4+947947*x^3-10081071*x^2+77889383*x-435638203)*y^6 +
  (x^6-77*x^5+2821*x^4-62881*x^3+947947*x^2-10081071*x+77889383)*y^7 +
  (x^5-77*x^4+2821*x^3-62881*x^2+947947*x-10081071)*y^8 +
  (x^4-77*x^3+2821*x^2-62881*x+947947)*y^9 +
  (x^3-77*x^2+2821*x-62881)*y^10 +
  (x^2-77*x+2821)*y^11 +
  (x-77)*y^12 +
  (1)*y^13

theorem diff {R : Type} [CommRing R] (x y : R) :
    (x-y)*q x y = f x - f y := by unfold q f; ring

theorem tangent (m : ℕ) (n t : ℤ) (a : n % m = t % m) : q n t % m = der t % m := by
  have en : (n:ZMod m) = (t:ZMod m) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr a
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  unfold q der
  push_cast
  rw [en]
  ring

def ending : H → ℤ := ![11,12,14,29,1670,2056,3012,4109,4707,5127,6153,6949]
def divi : H → ℤ := ![512,512,1024,4096,1024,256,512,4096,512,256,512,2048]
theorem divi_ok : ∀ i, divi i = 256 ∨ divi i = 512 ∨ divi i = 1024 ∨
    divi i = 2048 ∨ divi i = 4096 := by decide +kernel

theorem slope_ok : ∀ i, der (ending i) % (2*divi i) = divi i := by decide +kernel

set_option maxRecDepth 5000
set_option maxHeartbeats 15000000
private def Pass (t : ℤ) : Prop :=
    (256 ∣ der t → 2097152 ∣ f t) → (512 ∣ der t → 4194304 ∣ f t) →
    (1024 ∣ der t → 8388608 ∣ f t) → (2048 ∣ der t → 16777216 ∣ f t) →
    (4096 ∣ der t → 33554432 ∣ f t) → ∃ i, t = ending i
private instance (t : ℤ) : Decidable (Pass t) := by unfold Pass; infer_instance

private theorem test : ∀ r : Fin 256, 65536 ∣ f (r.val:ℤ) →
    ∀ x : Fin 32, Pass ((r.val:ℤ)+256*x.val) := by decide +kernel

theorem classes (n : ℤ) (h : 33554432 ∣ f n) : ∃ i, n % 8192 = ending i := by
  let t := n%8192
  have eq : n%8192 = t%8192 := by unfold t;omega
  have a : 8192 ∣ n-t := by unfold t;omega
  have b := tangent 8192 n t eq
  have key (m : ℤ) (u : m ∣ 8192) (v : 8192*m ∣ 33554432)
      (d : m ∣ der t) : 8192*m ∣ f t := by
    have sub : 8192 ∣ q n t - der t := by omega
    have w := dvd_add (dvd_trans u sub) d
    rw [sub_add_cancel] at w
    have e := mul_dvd_mul a w
    rw [diff] at e
    simpa using dvd_sub (dvd_trans v h) e
  let r : Fin 256 := ⟨(n%256).toNat,by omega⟩
  have er : (r.val:ℤ) = n%256 := by simp [r];omega
  have fe : 65536 ∣ f (r.val:ℤ) := by
    have qd : q n r.val % 256 = der r.val % 256 := tangent 256 n r.val (by norm_num;rw [er,Int.emod_emod])
    have all : ∀ y : Fin 256, der (y.val:ℤ)%256 = 0 := by decide +kernel
    rw [all] at qd
    have dvdq := Int.dvd_of_emod_eq_zero qd
    have e := mul_dvd_mul (show (256:ℤ) ∣ n-r.val by rw [er];omega) dvdq
    rw [diff] at e
    simpa using dvd_sub (dvd_trans (show (65536:ℤ) ∣ 33554432 by decide) h) e
  let x : Fin 32 := ⟨(t/256).toNat,by unfold t;omega⟩
  have tt := test r fe x
  have te : (r.val:ℤ)+256*x.val = t := by
    have ex : (x.val:ℤ) = t/256 := by change ((t/256).toNat:ℤ)=t/256; unfold t;omega
    rw [ex,er]
    unfold t;omega
  rw [te] at tt
  exact tt (key 256 (by decide) (by decide))
    (key 512 (by decide) (by decide))
    (key 1024 (by decide) (by decide))
    (key 2048 (by decide) (by decide))
    (key 4096 (by decide) (by decide))

-- One lemma handles any requested bit depth. A caller can compute the
-- twelve reference values directly and check them in Lean.
theorem matches_seed (n : ℤ) (k : ℕ) (lo : 13 ≤ k)
    (seed : H → ℤ) (hd : ∀ i, seed i % 8192 = ending i)
    (hs : ∀ i, 2^(k+12) ∣ f (seed i))
    (big : 2^(k+12) ∣ f n) : ∃ i, n ≡ seed i [ZMOD (2:ℤ)^k] := by
  obtain ⟨i,rem⟩ := classes n (dvd_trans (show (33554432:ℤ) ∣ (2:ℤ)^(k+12) from
    pow_dvd_pow (2:ℤ) (show 25 ≤ k+12 by omega)) big)
  refine ⟨i,?_⟩
  have e := tangent 8192 n (seed i) (rem.trans (hd i).symm)
  have et : der (seed i) % 8192 = der (ending i) % 8192 := by
    have ee : (seed i : ZMod 8192) = (ending i : ZMod 8192) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by change seed i % 8192 = ending i % 8192; rw [hd, ←rem,Int.emod_emod])
    apply (ZMod.intCast_eq_intCast_iff _ _ 8192).mp
    unfold der
    push_cast
    rw [ee]
  have ee := e.trans et
  have hder := slope_ok i
  let u := q n (seed i)/divi i
  have ue : q n (seed i)=u*divi i ∧ ¬2 ∣ u ∧ divi i ∣ (2:ℤ)^12 ∧ divi i ≠ 0 := by
    unfold u
    rcases divi_ok i with r|r|r|r|r <;> rw [r] at hder ⊢ <;> norm_num at hder ⊢ <;> omega
  have cp := Int.prime_two.coprime_iff_not_dvd.mpr ue.2.1
  have h : (2:ℤ)^(k+12) ∣ (n-seed i)*q n (seed i) := by
    rw [diff]
    exact dvd_sub big (hs i)
  rw [ue.1,←mul_assoc,pow_add] at h
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply cp.pow_left.dvd_of_dvd_mul_right
  exact (mul_dvd_mul_iff_right ue.2.2.2).mp (dvd_trans (mul_dvd_mul_left _ ue.2.2.1) h)

end Fourteen
