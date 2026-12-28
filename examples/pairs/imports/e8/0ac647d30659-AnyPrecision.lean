import DialTable

namespace Tenth
variable {M : ℕ}

/-- An arbitrarily long but fixed initial binary test of F is possible
    while keeping u a positive odd multiple of any prescribed odd M. -/
theorem lift_odd (odd : Odd M) (h : ℕ) :
    ∃ u : ℕ, Odd u ∧ M ∣ u ∧ 2^(h+3) ∣ 15+449*u^2 := by
  induction h with
  | zero =>
    refine ⟨M,odd,dvd_refl _,?_⟩
    have r := Nat.odd_iff.mp odd
    have test : ∀ k : Fin 8, k.val%2 = 1 → (15+449*k.val^2)%8=0 := by decide
    have base := test ⟨M%8,by omega⟩ (by simp;omega)
    change (15+449*(M%8)^2)%8=0 at base
    change 8 ∣ 15+449*M^2
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    simpa only [Nat.add_mod 15 (449 * (M%8)^2) 8, Nat.mul_mod 449 ((M%8)^2) 8] using base
  | succ h ih =>
    obtain ⟨u,ou,mu,c,eq⟩ := ih
    have split : 2^(h+1+3) = 2^(h+3)*2 := by rw [show h+1+3=h+3+1 by omega,pow_succ]
    rcases Nat.even_or_odd c with even|oc
    · refine ⟨u,ou,mu,?_⟩
      rw [eq,split]
      exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp even)
    have oe : Odd (449*u*M) := ((by decide : Odd (449:ℕ)).mul ou).mul odd
    have even (k a : ℕ) : Even (2^(k+1)*a) :=
      even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    have co : 2 ∣ c+449*u*M+449*(2^(h+1)*M^2) := by
      apply even_iff_two_dvd.mp
      exact (oc.add_odd oe).add ((even h (M^2)).mul_left _)
    have next : Odd (u+2^(h+2)*M) := ou.add_even (even (h+1) M)
    refine ⟨_,next,dvd_add mu (dvd_mul_left _ _),?_⟩
    rw [split,show 15+449*(u+2^(h+2)*M)^2 = 2^(h+3)*(c+449*u*M+449*(2^(h+1)*M^2)) by
      linear_combination (norm := ring_nf) eq]
    exact Nat.mul_dvd_mul_left _ co

theorem nine (odd : Odd M) (h first : ℕ) :
    ∃ n u : ℕ, first ≤ n ∧ 0<u ∧ Odd u ∧ 15*u < 2^n ∧
      agrees (2^h*M) n u 6735 := by
  obtain ⟨u,par,um,dv⟩ := lift_odd odd h
  have pos : 0<u := by obtain ⟨x,hx⟩ := par;omega
  have many : 1 ≤ M.totient :=
    Nat.totient_pos.mpr (by obtain ⟨x,hx⟩ := odd;omega)
  let n := M.totient*(first+h+15*u)
  have big : first+h+15*u ≤ n := by
    simpa only [one_mul] using Nat.mul_le_mul_right (first+h+15*u) many
  have cp := Nat.coprime_two_left.mpr odd
  refine ⟨n,u,by omega,pos,par,lt_of_le_of_lt (by omega : 15*u ≤ n) Nat.lt_two_pow_self,?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (cp.pow_left h)).mp
  constructor
  · have large : 2^h ∣ 2^n := pow_dvd_pow _ (by omega)
    have pay : 2^h ∣ 15+449*u^2 := dvd_trans (pow_dvd_pow _ (by omega)) dv
    have eq : base (2^n) u=449*(15+449*u^2)+678226*2^n*u := by unfold base;ring
    rw [eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_right pay _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right large _) _))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_trans large (dvd_pow_self _ (by decide))) _)).symm
  · have L : 2^n ≡ 1 [MOD M] := by
      unfold n
      rw [pow_mul]
      simpa using (Nat.ModEq.pow_totient cp).pow (first+h+15*u)
    have U := Nat.modEq_zero_iff_dvd.mpr um
    have left : base (2^n) u ≡ base 1 0 [MOD M] := by unfold base;gcongr
    apply left.trans
    change 1^2*6735 ≡ (2^n)^2*6735 [MOD M]
    exact (L.symm.pow 2).mul_right _

end Tenth
