import Unbounded
import FullCount

namespace Stripes.Full
open Window.Roots

/-- Even a prescribed arithmetic progression contains a subprogression
    on which every allowance loses at least 2h places. -/
theorem subprogression (h a m : ℕ) (pos : 0 < m) :
    ∃ d c : ℕ, 0 < d ∧ m ∣ d ∧ c < d ∧
      ∀ k : ℕ, k ≡ c [MOD d] → k ≡ a [MOD m] ∧ (places k).card + 2*h ≤ k := by
  obtain ⟨r,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨p,R,le,lt,forced⟩ := unbounded_in_class h r (a % 2^r)
    (Nat.mod_lt _ (Nat.two_pow_pos _))
  have co := Nat.coprime_two_left.mpr odd
  obtain ⟨c,left,right⟩ := Nat.chineseRemainder (co.pow_left p) R a
  have dv : 2^r ∣ 2^p := pow_dvd_pow _ le
  have mul : m ∣ 2^p*u := by rw [eq]; exact Nat.mul_dvd_mul dv (dvd_refl _)
  have upos : 0 < u := by obtain ⟨z,hz⟩ := odd; omega
  have big := Nat.mul_pos (Nat.two_pow_pos p) upos
  refine ⟨2^p*u,c%(2^p*u),big,mul,Nat.mod_lt _ big,?_⟩
  intro k hk
  have rem : k ≡ c [MOD 2^p*u] := by rwa [Nat.ModEq,Nat.mod_mod] at hk
  have start := (rem.of_dvd (Nat.dvd_mul_right _ _)).trans left
  have first := forced k (Eq.trans start (Nat.mod_eq_of_lt lt))
  refine ⟨?_,first.2⟩
  rw [eq]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (co.pow_left r)).mp
    ⟨first.1,(rem.of_dvd (Nat.dvd_mul_left _ _)).trans right⟩

theorem progression_late (h a m cutoff : ℕ) (pos : 0 < m) :
    ∃ k : ℕ, cutoff < k ∧ k ≡ a [MOD m] ∧ (places k).card + 2*h ≤ k := by
  obtain ⟨d,c,big,_,_,forced⟩ := subprogression h a m pos
  refine ⟨d*(cutoff+1)+c,?_,forced _ Nat.ModEq.modulus_mul_add⟩
  have le := Nat.mul_le_mul_right (cutoff+1) (show 1 ≤ d from big)
  omega

/-- There are conflicting answers in the same class beyond every
    cutoff, even when the proposed period has odd prime factors. -/
theorem contrast (m cutoff h : ℕ) (pos : 0 < m) :
    ∃ x y : ℕ, cutoff < x ∧ x < y ∧ x ≡ y [MOD m] ∧
      (places x).card = x ∧ (places y).card + 2*h ≤ y := by
  obtain ⟨y,lt,same,drop⟩ := progression_late h (2^cutoff) m (2^cutoff) pos
  exact ⟨2^cutoff,y,Nat.lt_two_pow_self,lt,same.symm,dyadic_count _,drop⟩

theorem no_period (m cutoff : ℕ) (pos : 0 < m) :
    ¬ ∀ k : ℕ, cutoff ≤ k →
      ((places (k+m)).card = k+m ↔ (places k).card = k) := by
  intro periodic
  obtain ⟨x,y,above,larger,same,full,drop⟩ := contrast m cutoff 1 pos
  obtain ⟨j,eq⟩ := (Nat.modEq_iff_dvd' larger.le).mp same
  have go (i : ℕ) : (places (x+m*i)).card = x+m*i := by
    induction i with
    | zero => simpa using full
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (periodic _ (by omega)).mpr ih
  have impossible := go j
  rw [show x+m*j=y by omega] at impossible
  omega

end Stripes.Full
