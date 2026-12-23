import Roots10

namespace Ten

-- Coefficients in Y of the divided difference Q(X,Y).
def qvec (x : ℤ) : E :=
  ⟨1*x^9-35*x^8+600*x^7-5790*x^6+36813*x^5-140595*x^4+408050*x^3-382060*x^2+1368936*x^1+2342880,
   1*x^8-35*x^7+600*x^6-5790*x^5+36813*x^4-140595*x^3+408050*x^2-382060*x^1+1368936,
   1*x^7-35*x^6+600*x^5-5790*x^4+36813*x^3-140595*x^2+408050*x^1-382060,
   1*x^6-35*x^5+600*x^4-5790*x^3+36813*x^2-140595*x^1+408050,
   1*x^5-35*x^4+600*x^3-5790*x^2+36813*x^1-140595,
   1*x^4-35*x^3+600*x^2-5790*x^1+36813,
   1*x^3-35*x^2+600*x^1-5790,
   1*x^2-35*x^1+600,
   1*x^1-35,
   1⟩

def q {R : Type} [CommRing R] (x y : R) : R :=
  (1*x^9-35*x^8+600*x^7-5790*x^6+36813*x^5-140595*x^4+408050*x^3-382060*x^2+1368936*x^1+2342880)*y^0 +
  (1*x^8-35*x^7+600*x^6-5790*x^5+36813*x^4-140595*x^3+408050*x^2-382060*x^1+1368936)*y^1 +
  (1*x^7-35*x^6+600*x^5-5790*x^4+36813*x^3-140595*x^2+408050*x^1-382060)*y^2 +
  (1*x^6-35*x^5+600*x^4-5790*x^3+36813*x^2-140595*x^1+408050)*y^3 +
  (1*x^5-35*x^4+600*x^3-5790*x^2+36813*x^1-140595)*y^4 +
  (1*x^4-35*x^3+600*x^2-5790*x^1+36813)*y^5 +
  (1*x^3-35*x^2+600*x^1-5790)*y^6 +
  (1*x^2-35*x^1+600)*y^7 +
  (1*x^1-35)*y^8 +
  (1)*y^9

theorem ev_q (n : ℤ) (z : D) : (qvec n).ev z = q (n:D) z := by
  unfold qvec q E.ev
  push_cast
  ring

theorem diff {R : Type} [CommRing R] (x y : R) :
    (x-y)*q x y = f x - f y := by unfold q f; ring

theorem tangent (n t : ℤ) (a : n % 512 = t % 512) : q n t % 512 = der t % 512 := by
  have en : (n:ZMod 512) = (t:ZMod 512) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr a
  apply (ZMod.intCast_eq_intCast_iff _ _ 512).mp
  unfold q der
  push_cast
  rw [en]
  ring

private theorem classes (n : ℤ) (h : 131072 ∣ f n) : ∃ i, n % 512 = seed i % 512 := by
  have tab : ∀ x : Fin 512, let t := (x.val:ℤ)
      (32 ∣ der t → 16384 ∣ f t) → (64 ∣ der t → 32768 ∣ f t) →
      (256 ∣ der t → 131072 ∣ f t) → ∃ i, t = seed i % 512 := by
    decide +kernel
  let t := n%512
  have eq : n%512 = t%512 := by unfold t;omega
  have a : 512 ∣ n-t := by unfold t;omega
  have b := tangent n t eq
  have key (m : ℤ) (u : m ∣ 512) (v : 512*m ∣ 131072)
      (d : m ∣ der t) : 512*m ∣ f t := by
    have sub : 512 ∣ q n t - der t := by omega
    have w := dvd_add (dvd_trans u sub) d
    rw [sub_add_cancel] at w
    have e := mul_dvd_mul a w
    rw [diff] at e
    simpa using dvd_sub (dvd_trans v h) e
  have a1 := key 32 (by decide) (by decide)
  have a2 := key 64 (by decide) (by decide)
  have a3 := key 256 (by decide) (by decide)
  have tt := tab ⟨t.toNat,by unfold t;omega⟩
  change (32 ∣ der (t.toNat:ℤ) → 16384 ∣ f (t.toNat:ℤ)) → _ at tt
  rw [show (t.toNat:ℤ)=t by unfold t;omega] at tt
  exact tt a1 a2 a3

-- At most eight factors of two can be lost in the divided difference.
theorem matches_seed (n : ℤ) (k : ℕ) (lo : 9 ≤ k) (hi : k ≤ 96)
    (big : 2^(k+8) ∣ f n) : ∃ i, n ≡ seed i [ZMOD (2:ℤ)^k] := by
  obtain ⟨i,rem⟩ := classes n (dvd_trans (show (131072:ℤ) ∣ (2:ℤ)^(k+8) from
    pow_dvd_pow (2:ℤ) (show 17 ≤ k+8 by omega)) big)
  refine ⟨i,?_⟩
  obtain ⟨sd,hk,hder⟩ := good_seeds i
  have e := tangent n (seed i) rem
  let u := q n (seed i)/divi i
  have ue : q n (seed i)=u*divi i ∧ ¬2 ∣ u ∧ divi i ∣ (2:ℤ)^8 ∧ divi i ≠ 0 := by
    unfold u
    rcases hk with r|r|r <;> rw [r] at hder ⊢ <;> norm_num at hder ⊢ <;> omega
  have cp := Int.prime_two.coprime_iff_not_dvd.mpr ue.2.1
  have h : (2:ℤ)^(k+8) ∣ (n-seed i)*q n (seed i) := by
    rw [diff]
    exact dvd_sub big (dvd_trans (pow_dvd_pow (2:ℤ) (by omega : k+8≤105)) sd)
  rw [ue.1,←mul_assoc,pow_add] at h
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply cp.pow_left.dvd_of_dvd_mul_right
  exact (mul_dvd_mul_iff_right ue.2.2.2).mp (dvd_trans (mul_dvd_mul_left _ ue.2.2.1) h)

end Ten
