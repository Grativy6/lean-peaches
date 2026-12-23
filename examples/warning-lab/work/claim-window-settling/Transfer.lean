import NearPrime

noncomputable section
namespace Window.Settling
open Window.Census Polynomial

-- A prime need not be close if the smaller test survives reduction.
theorem offset {p h : ℕ} (hp : p.Prime) (odd : 2<p) (lt : h<p)
    (ok : ¬(p:ℤ) ∣ testNumber h 0) : testNumber (p+h) 0 ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro bad
  obtain ⟨g,_,big,dv,_⟩ := inherited hp odd lt bad
  have factor : 4 ≤ h := by
    by_contra! low
    exact near_prime hp odd lt (by omega) bad
  have h' : (cleared h).derivative.natDegree ≤ h-1 := by
    rw [natDegree_derivative,(cleared_degree h).2]
  obtain ⟨u,v,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant (level h 0) _
    (level_degree h 0 (by omega)).2.le h' (.inl (by omega))
  change _ = C (testNumber h 0) at e
  rw [level,Nat.cast_zero,mul_zero,map_zero,sub_zero] at e
  let φ := Int.castRingHom (ZMod p)
  have transferred := congrArg (Polynomial.map φ) e
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,←derivative_map,map_C] at transferred
  let f := (cleared h).map φ
  have both : g ∣ f ∧ g ∣ f.derivative := by
    obtain ⟨w,hw⟩ := dv
    change f = g^2*w at hw
    rw [hw,pow_two,derivative_mul,derivative_mul]
    have simple := dvd_mul_right g g
    exact ⟨dvd_mul_of_dvd_left simple _,dvd_add
      (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left simple _)⟩
  have d : g ∣ C (φ (testNumber h 0)) :=
    dvd_trans (dvd_add (dvd_mul_of_dvd_left both.1 _) (dvd_mul_of_dvd_left both.2 _))
      (dvd_of_eq transferred)
  have nz : φ (testNumber h 0) ≠ 0 :=
    fun z => ok ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
  have le := natDegree_le_of_dvd d (C_ne_zero.mpr nz)
  rw [natDegree_C] at le
  omega

theorem shifted_family {h : ℕ} (ok : testNumber h 0 ≠ 0) (p : ℕ)
    (hp : p.Prime) (hi : max 2 (max h (testNumber h 0).natAbs) < p) :
    testNumber (p+h) 0 ≠ 0 ∧ ∃ J c, Settled (p+h) J c := by
  have cop : ¬(p:ℤ) ∣ testNumber h 0 := by
    rw [Int.natCast_dvd]
    exact fun dv => (Nat.not_le.mpr (by omega : (testNumber h 0).natAbs<p))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ok) dv)
  have v := offset hp (by omega) (by omega) cop
  exact ⟨v,settled_of_test (by omega) v⟩

theorem two_primes {q : ℕ} (hq : q.Prime) :
    ∃ L, ∀ p : ℕ, p.Prime → L < p → ∃ J c, Settled (p+q) J c :=
  ⟨_,fun p hp le => (shifted_family (prime_test q 0 hq) p hp le).2⟩

end Window.Settling
