import Crossing

/-! The price of asking for *every* output modulus while keeping only
the original prime remainders. -/
namespace PrimeWorkshop.Small
open CleanPeaches.Residue

theorem parity_upgrade {f : ℕ → ℕ} (h : parityOnly f) : upgrade f := by
  intro xs ys old
  apply (all_moduli ..).mp
  constructor
  · simpa only [no_rows,List.map_eq_nil_iff] using old.1
  intro m _ r
  have t := via_parity h m xs ys old
  simpa [forces,agrees_iff,no_rows,common,t.1] using
    (and_congr (not_congr t.1) (t.2 r))

theorem upgraded_iff (f : ℕ → ℕ) : upgrade f ↔ parityOnly f := by
  refine ⟨fun h ↦ ?_,parity_upgrade⟩
  have all : Shape.Safe f := fun _ _ eq ↦ h _ _ (from_full eq)
  have primes : atPrimes f := fun p _ _ _ s ↦ full_determines (h _ _ s) p
  rcases (both f).mp ⟨all,primes⟩ with ⟨a,b,form⟩|period
  · have t := full_determines (h _ _ (matched 0)) (4*a)
    have hold : common (fun x ↦ f x % (4*a)) [0,0+4] (b % (4*a)) := by
      simp [common,form,show a*4 = 4*a by omega,Nat.add_mod]
    have atTwo := (t.2 _).mp hold (0+2) (by simp)
    have eq : 2*a+b ≡ b [MOD 4*a] := by
      change (2*a+b)%(4*a) = b%(4*a)
      simpa [form,show a*2=2*a by omega] using atTwo
    have div : 4*a ∣ 2*a := by
      have k := Nat.ModEq.add_right_cancel' b (show 2*a+b ≡ 0+b [MOD 4*a] by simpa using eq)
      exact Nat.modEq_zero_iff_dvd.mp k
    have za : a=0 := by
      by_contra nz
      have := Nat.le_of_dvd (by omega) div
      omega
    intro n
    simp [form,za]
  · exact period

theorem wave_cross :
    Shape.Safe PrimeTest.wave ∧ ¬ atPrimes PrimeTest.wave := by
  refine ⟨PrimeTest.wave_safe,fun h ↦ ?_⟩
  have bad := h 3 (by decide) _ _ (matched 0)
  have forced : common (fun x ↦ PrimeTest.wave x % 3) [0,0+4] 0 := by
    simp [common,PrimeTest.wave]
  have := (bad.2 0).mp forced (0+2) (by simp)
  revert this
  decide +kernel

def doubleThree (n : ℕ) := 2*(n%3)

theorem other_cross : atPrimes doubleThree ∧ ¬ Shape.Safe doubleThree := by
  constructor
  · intro p hp
    apply enlarge (q:=3)
    apply enough
    intro x z ne
    have different : z%3 ≠ x%3 := fun e ↦ ne (by simp only [doubleThree,e])
    have cop : p.Coprime 2 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro div
      have pe : p=2 := (Nat.prime_two.eq_one_or_self_of_dvd p div).resolve_left hp.ne_one
      subst p
      exact ne (by simp [doubleThree])
    have large : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨k,h⟩ := Nat.coprime_two_right.mp cop
      omega
    refine ⟨3,⟨by decide,le_rfl⟩,different,?_⟩
    intro y eq
    have h : 2*(y%3) ≡ 2*(x%3) [MOD p] := eq
    exact (h.cancel_left_of_coprime cop).eq_of_lt_of_lt (by omega) (by omega)
  · intro h
    have e := h [0,2] [0,2,4] (by decide +kernel)
    revert e
    decide +kernel

#print axioms upgraded_iff
#print axioms wave_cross
#print axioms other_cross
end PrimeWorkshop.Small
