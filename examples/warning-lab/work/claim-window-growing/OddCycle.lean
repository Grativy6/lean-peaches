import LeadingDigits

namespace Window.Growing
open Window.K Window.Warning Window.Warning.Lift Window.Meters

variable {k m n d L r s b a x y : ℕ}

def Attainable (k m b : ℕ) := ∃ r, ways r k ≡ 2^b [MOD m]

def oddTail (s : ℕ) := s / 2^s.factorization 2
def cycle (k m : ℕ) :=
  if m.gcd k.factorial=1 then m else oddTail k.factorial*m

theorem tail_eq (s : ℕ) : 2^s.factorization 2 * oddTail s=s :=
  Nat.ordProj_mul_ordCompl_eq_self s 2

theorem coprime (hm : Odd m) : Nat.Coprime 2 (cycle k m) := by
  have h := Nat.coprime_two_left.mpr hm
  unfold cycle
  split
  · exact h
  · exact (Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero _)).mul_right h

theorem cycle_positive (hm : Odd m) : 0<cycle k m :=
  (Nat.coprime_two_left.mp (coprime hm)).pos

theorem odd_repeat (hm : Odd m) (e : x ≡ y [MOD cycle k m]) :
    ways x k ≡ ways y k [MOD m] := by
  unfold cycle at e
  split at e
  · next cheap => exact Nat.ModEq.cancel_left_of_coprime cheap (congruence k e).2
  · have full := (congruence k e).2
    have pc : Nat.Coprime 2 (oddTail k.factorial*m) :=
      (Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero _)).mul_right
        (Nat.coprime_two_left.mpr hm)
    have ne : oddTail k.factorial≠0 := (Nat.coprime_two_left.mp
      (Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero k))).pos.ne'
    have expand (n : ℕ) : k.factorial*n=2^k.factorial.factorization 2*(oddTail k.factorial*n) := by
      rw [←Nat.mul_assoc,tail_eq]
    rw [expand,expand] at full
    exact Nat.ModEq.mul_left_cancel' ne (Nat.ModEq.cancel_left_of_coprime
      (pc.symm.pow_right _).gcd_eq_one full)

theorem finite_test (hm : Odd m) :
    Attainable k m b ↔ ∃ r<cycle k m, ways r k ≡ 2^b [MOD m] := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_,Nat.mod_lt r (cycle_positive hm),(odd_repeat hm (Nat.mod_modEq _ _)).trans h⟩
  · rintro ⟨r,_,h⟩
    exact ⟨r,h⟩

theorem periodic_exponents (e : 2^a ≡ 2^b [MOD m]) :
    Attainable k m a ↔ Attainable k m b :=
  ⟨fun ⟨r,h⟩ => ⟨r,h.trans e⟩,fun ⟨r,h⟩ => ⟨r,h.trans e.symm⟩⟩

theorem accepted_multiples (good : 2^a ≡ 1 [MOD m]) (le : r≤k) (j : ℕ) :
    Attainable k m (r+a*j) := by
  refine ⟨r,?_⟩
  have eq := (good.pow j).mul_left (2^r)
  rw [←pow_mul,one_pow,mul_one,←pow_add] at eq
  rw [saturated r k le]
  exact eq.symm

theorem complete_residues (good : 2^a ≡ 1 [MOD m]) (len : 0<a) (short : a≤k+1)
    (b : ℕ) : Attainable k m b := by
  have u := Nat.mod_lt b len
  have t := accepted_multiples good (by omega : b%a≤k) (b/a)
  rwa [Nat.mod_add_div] at t

end Window.Growing
