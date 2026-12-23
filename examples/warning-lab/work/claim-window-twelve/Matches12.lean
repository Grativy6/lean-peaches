import Roots12

namespace Twelve
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

-- Coefficients in Y of the divided difference Q(X,Y).
def qvec (x : ℤ) : E :=
  ⟨1*x^11-54*x^10+1397*x^9-21450*x^8+218823*x^7-1508562*x^6+7374191*x^5-23551110*x^4+58206676*x^3-48306984*x^2+173699712*x^1+312888960,
   1*x^10-54*x^9+1397*x^8-21450*x^7+218823*x^6-1508562*x^5+7374191*x^4-23551110*x^3+58206676*x^2-48306984*x^1+173699712,
   1*x^9-54*x^8+1397*x^7-21450*x^6+218823*x^5-1508562*x^4+7374191*x^3-23551110*x^2+58206676*x^1-48306984,
   1*x^8-54*x^7+1397*x^6-21450*x^5+218823*x^4-1508562*x^3+7374191*x^2-23551110*x^1+58206676,
   1*x^7-54*x^6+1397*x^5-21450*x^4+218823*x^3-1508562*x^2+7374191*x^1-23551110,
   1*x^6-54*x^5+1397*x^4-21450*x^3+218823*x^2-1508562*x^1+7374191,
   1*x^5-54*x^4+1397*x^3-21450*x^2+218823*x^1-1508562,
   1*x^4-54*x^3+1397*x^2-21450*x^1+218823,
   1*x^3-54*x^2+1397*x^1-21450,
   1*x^2-54*x^1+1397,
   1*x^1-54,
   1⟩

def q {R : Type} [CommRing R] (x y : R) : R :=
  (1*x^11-54*x^10+1397*x^9-21450*x^8+218823*x^7-1508562*x^6+7374191*x^5-23551110*x^4+58206676*x^3-48306984*x^2+173699712*x^1+312888960)*y^0 +
  (1*x^10-54*x^9+1397*x^8-21450*x^7+218823*x^6-1508562*x^5+7374191*x^4-23551110*x^3+58206676*x^2-48306984*x^1+173699712)*y^1 +
  (1*x^9-54*x^8+1397*x^7-21450*x^6+218823*x^5-1508562*x^4+7374191*x^3-23551110*x^2+58206676*x^1-48306984)*y^2 +
  (1*x^8-54*x^7+1397*x^6-21450*x^5+218823*x^4-1508562*x^3+7374191*x^2-23551110*x^1+58206676)*y^3 +
  (1*x^7-54*x^6+1397*x^5-21450*x^4+218823*x^3-1508562*x^2+7374191*x^1-23551110)*y^4 +
  (1*x^6-54*x^5+1397*x^4-21450*x^3+218823*x^2-1508562*x^1+7374191)*y^5 +
  (1*x^5-54*x^4+1397*x^3-21450*x^2+218823*x^1-1508562)*y^6 +
  (1*x^4-54*x^3+1397*x^2-21450*x^1+218823)*y^7 +
  (1*x^3-54*x^2+1397*x^1-21450)*y^8 +
  (1*x^2-54*x^1+1397)*y^9 +
  (1*x^1-54)*y^10 +
  (1)*y^11

theorem ev_q (n : ℤ) (z : D) : (qvec n).ev z = q (n:D) z := by
  unfold qvec q E.ev
  push_cast
  ring

theorem diff {R : Type} [CommRing R] (x y : R) :
    (x-y)*q x y = f x - f y := by unfold q f; ring

theorem tangent (n t : ℤ) (a : n % 1024 = t % 1024) : q n t % 1024 = der t % 1024 := by
  have en : (n:ZMod 1024) = (t:ZMod 1024) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr a
  apply (ZMod.intCast_eq_intCast_iff _ _ 1024).mp
  unfold q der
  push_cast
  rw [en]
  ring

private theorem classes (n : ℤ) (h : 524288 ∣ f n) : ∃ i, n % 1024 = seed i % 1024 := by
  have tab : ∀ x : Fin 1024, let t := (x.val:ℤ)
      (128 ∣ der t → 131072 ∣ f t) → (256 ∣ der t → 262144 ∣ f t) →
      (512 ∣ der t → 524288 ∣ f t) → ∃ i, t = seed i % 1024 := by
    decide +kernel
  let t := n%1024
  have eq : n%1024 = t%1024 := by unfold t;omega
  have a : 1024 ∣ n-t := by unfold t;omega
  have b := tangent n t eq
  have key (m : ℤ) (u : m ∣ 1024) (v : 1024*m ∣ 524288)
      (d : m ∣ der t) : 1024*m ∣ f t := by
    have sub : 1024 ∣ q n t - der t := by omega
    have w := dvd_add (dvd_trans u sub) d
    rw [sub_add_cancel] at w
    have e := mul_dvd_mul a w
    rw [diff] at e
    simpa using dvd_sub (dvd_trans v h) e
  have a1 := key 128 (by decide) (by decide)
  have a2 := key 256 (by decide) (by decide)
  have a3 := key 512 (by decide) (by decide)
  have tt := tab ⟨t.toNat,by unfold t;omega⟩
  change (128 ∣ der (t.toNat:ℤ) → 131072 ∣ f (t.toNat:ℤ)) → _ at tt
  rw [show (t.toNat:ℤ)=t by unfold t;omega] at tt
  exact tt a1 a2 a3

-- At most nine factors of two can be lost in the divided difference.
theorem matches_seed (n : ℤ) (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 416)
    (big : 2^(k+9) ∣ f n) : ∃ i, n ≡ seed i [ZMOD (2:ℤ)^k] := by
  obtain ⟨i,rem⟩ := classes n (dvd_trans (show (524288:ℤ) ∣ (2:ℤ)^(k+9) from
    pow_dvd_pow (2:ℤ) (show 19 ≤ k+9 by omega)) big)
  refine ⟨i,?_⟩
  obtain ⟨sd,hk,hder⟩ := good_seeds i
  have e := tangent n (seed i) rem
  let u := q n (seed i)/divi i
  have ue : q n (seed i)=u*divi i ∧ ¬2 ∣ u ∧ divi i ∣ (2:ℤ)^9 ∧ divi i ≠ 0 := by
    unfold u
    rcases hk with r|r|r <;> rw [r] at hder ⊢ <;> norm_num at hder ⊢ <;> omega
  have cp := Int.prime_two.coprime_iff_not_dvd.mpr ue.2.1
  have h : (2:ℤ)^(k+9) ∣ (n-seed i)*q n (seed i) := by
    rw [diff]
    exact dvd_sub big (dvd_trans (pow_dvd_pow (2:ℤ) (by omega : k+9≤426)) sd)
  rw [ue.1,←mul_assoc,pow_add] at h
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply cp.pow_left.dvd_of_dvd_mul_right
  exact (mul_dvd_mul_iff_right ue.2.2.2).mp (dvd_trans (mul_dvd_mul_left _ ue.2.2.1) h)

end Twelve
