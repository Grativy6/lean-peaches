import SmallCertificate
noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Window.K Window.Warning

theorem first_factor {k : ℕ} (hk : 0<k) :
    ∃ G : ℤ[X], G.Monic ∧ Prime G ∧ G ∣ cleared k := by
  obtain ⟨m,d⟩ := cleared_degree k
  obtain ⟨g,i,h⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos _ (by rwa [d] : 0<(cleared k).natDegree)) m.ne_zero
  obtain ⟨z,e⟩ := h
  have u := m.leadingCoeff
  rw [e,leadingCoeff_mul] at u
  rcases Int.eq_one_or_neg_one_of_mul_eq_one u with plus|minus
  · exact ⟨g,plus,i.prime,⟨z,e⟩⟩
  · exact ⟨-g,by rw [Monic,leadingCoeff_neg,minus,neg_neg],
      ((Associated.refl g).neg_right.irreducible i).prime,
      ⟨-z,by rw [neg_mul_neg,e]⟩⟩

theorem pure {k : ℕ} {G : ℤ[X]} (m : G.Monic) (p : 0<G.natDegree)
    (take : ∀ H : ℤ[X], H ∣ cleared k → 0<H.natDegree → G ∣ H)
    (f : ℤ[X]) (mon : f.Monic) (factor : f ∣ cleared k) :
    ∃ e : ℕ, f = G^e := by
  induction f using WellFounded.induction (measure (fun p : ℤ[X] => p.natDegree)).wf with
  | h f ih =>
    by_cases deg : f.natDegree=0
    · have l := mon.leadingCoeff
      rw [leadingCoeff,deg] at l
      exact ⟨0,by rw [pow_zero];simpa [l] using eq_C_of_natDegree_eq_zero deg⟩
    obtain ⟨Q,e⟩ := take f factor (Nat.pos_of_ne_zero deg)
    have qm := m.of_mul_monic_left (e ▸ mon)
    have lt : Q.natDegree<f.natDegree := by
      rw [e,natDegree_mul m.ne_zero qm.ne_zero]
      omega
    obtain ⟨i,hi⟩ := ih Q lt qm (dvd_trans ⟨G,by rw [e,mul_comm]⟩ factor)
    exact ⟨i+1,by rw [e,hi,pow_succ']⟩

-- One sufficiently late hit already forces primality in ℤ[X].
theorem forced_prime {k x : ℕ} (hk : 0<k) (hit : Extra x k)
    (large : threshold k≤x.log2) : Prime (cleared k) := by
  obtain ⟨g,mon,prime,dv⟩ := first_factor hk
  obtain ⟨f,d⟩ := cleared_degree k
  have p := natDegree_pos_of_not_isUnit_of_dvd_monic f prime.not_isUnit dv
  have limit (H : ℤ[X]) (h : H ∣ cleared k) : H.natDegree ≤ k := by
    rw [←d]
    exact natDegree_le_of_dvd h f.ne_zero
  have take (H : ℤ[X]) (h : H ∣ cleared k) (pos : 0<H.natDegree) : g ∣ H :=
    obstruct (sample_factor dv) (sample_factor h) p pos (limit _ dv) (limit _ h) prime x
      (factor_forced dv p hit large) (factor_forced h pos hit large)
  obtain ⟨j,e⟩ := pure mon p take _ f (dvd_refl _)
  rw [two_rows hk g e,pow_one] at e
  exact e.symm ▸ prime

theorem derivative_cert {k : ℕ} (hk : 2≤k) (prime : Prime (cleared k)) :
    ∃ (c : ℤ) (A B : ℤ[X]), c≠0 ∧ c.natAbs<2^depth k ∧
      A*cleared k+B*(cleared k).derivative=C c := by
  have deg := (cleared_degree k).2
  have de := natDegree_derivative (cleared k)
  apply constant (sample_cleared k) (sample_derivative k) (by omega) (by omega)
    deg.le (by omega) prime
  intro dv
  have ne : (cleared k).derivative ≠ 0 := by rw [Ne,derivative_eq_zero,deg];omega
  have := natDegree_le_of_dvd dv ne
  omega

theorem visible_derivative {k x : ℕ} (hk : 2≤k) (hit : Extra x k)
    (large : threshold k≤x.log2) :
    ¬(2:ℤ)^depth k ∣ (cleared k).derivative.eval (x:ℤ) := by
  intro d
  obtain ⟨c,A,B,ne,small,e⟩ := derivative_cert hk (forced_prime (by omega) hit large)
  have base := factor_forced (dvd_refl _) (by rw [(cleared_degree k).2];omega) hit large
  have eq := congrArg (eval (x:ℤ)) e
  rw [eval_add,eval_mul,eval_mul,eval_C] at eq
  exact small.not_ge (absolute_floor ne ((dvd_add (dvd_mul_of_dvd_right base (A.eval x))
    (dvd_mul_of_dvd_right d (B.eval x))).trans (dvd_of_eq eq)))

end Window.Slots
