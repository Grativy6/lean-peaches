import Accumulation

noncomputable section
namespace Window.FiniteHits
open Polynomial Window.K Window.Warning Window.Settling

-- Repeatedly strip the same monic minimal polynomial.
theorem pure_power {k : ℕ} {z : D} (h : Accumulates k z)
    (hz : IsIntegral ℤ z) (f : ℤ[X]) (mon : f.Monic) (factor : f ∣ cleared k) :
    ∃ e : ℕ, f = minpoly ℤ z ^ e := by
  let g := minpoly ℤ z
  have m : g.Monic := minpoly.monic hz
  have p : 0 < g.natDegree := minpoly.natDegree_pos hz
  induction f using WellFounded.induction (measure (fun p : ℤ[X] => p.natDegree)).wf with
  | h f ih =>
    by_cases deg : f.natDegree = 0
    · have l := mon.leadingCoeff
      rw [leadingCoeff,deg] at l
      exact ⟨0,by rw [pow_zero];simpa [l] using eq_C_of_natDegree_eq_zero deg⟩
    have root := common h f factor (Nat.pos_of_ne_zero deg)
    obtain ⟨q,e⟩ := (show g ∣ f from minpoly.isIntegrallyClosed_dvd hz root)
    have qm := m.of_mul_monic_left (e ▸ mon)
    have lt : q.natDegree < f.natDegree := by
      rw [e,natDegree_mul m.ne_zero qm.ne_zero]
      omega
    obtain ⟨i,hi⟩ := ih q lt qm (dvd_trans ⟨g,by rw [e,mul_comm]⟩ factor)
    exact ⟨i+1,by rw [e,hi,pow_succ']⟩

theorem two_rows {k e : ℕ} (hk : 0<k) (g : ℤ[X]) (pure : cleared k = g^e) : e=1 := by
  have a := cleared_at 0 k
  have b := cleared_at 1 k
  rw [pure,eval_pow,ways] at a
  rw [pure,eval_pow,saturated 1 k hk] at b
  have abs0 : (g.eval 0).natAbs^e = k.factorial := by
    have eq := congrArg Int.natAbs a
    simpa [Int.natAbs_pow] using eq
  have abs1 : (g.eval 1).natAbs^e = k.factorial * 2 := by
    have eq := congrArg Int.natAbs b
    simpa [Int.natAbs_pow,Int.natAbs_mul] using eq
  have c0 : e ∣ k.factorial.factorization 2 := by
    rw [←abs0,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  have c1 : e ∣ (k.factorial*2).factorization 2 := by
    rw [←abs1,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  rw [Nat.factorization_mul (Nat.factorial_ne_zero k) (by decide),Finsupp.add_apply,
      Nat.prime_two.factorization_self] at c1
  exact Nat.dvd_one.mp ((Nat.dvd_add_right c0).mp c1)

theorem minimal {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0 < k) :
    cleared k = minpoly ℤ z := by
  obtain ⟨mon,deg⟩ := cleared_degree k
  have pos := common h _ (dvd_refl _) (by rwa [deg])
  have integral : IsIntegral ℤ z := ⟨_,mon,pos⟩
  obtain ⟨e,eq⟩ := pure_power h integral _ mon (dvd_refl _)
  rw [two_rows hk _ eq,pow_one] at eq
  exact eq

theorem simple {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0<k) :
    aeval z (cleared k).derivative ≠ 0 := by
  obtain ⟨mon,deg⟩ := cleared_degree k
  have pos := common h _ (dvd_refl _) (by rwa [deg])
  have integral : IsIntegral ℤ z := ⟨_,mon,pos⟩
  intro zero
  have dv := minpoly.isIntegrallyClosed_dvd integral zero
  rw [←minimal h hk] at dv
  have ne : (cleared k).derivative ≠ 0 := by rw [Ne,derivative_eq_zero,deg];omega
  have le := natDegree_le_of_dvd dv ne
  rw [natDegree_derivative,deg] at le
  omega

end Window.FiniteHits
