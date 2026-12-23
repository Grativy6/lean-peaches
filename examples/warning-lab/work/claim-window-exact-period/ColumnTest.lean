import DifferencesAt
namespace Window.Periods

variable {m D p k i : ℕ}

theorem marked (hd : 0<D) (hi : 0 < i) :
    D*(D-1).choose (i-1)=D.choose i*i := by
  simpa only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hd] using
    Nat.add_one_mul_choose_eq (D-1) (i-1)

/-- At the previous row each entry alternates with the preceding one
    modulo p while the lower columns vanish. In particular it is a unit. -/
theorem previous (hd : 0<D) (hp : p.Prime) (dv : p∣m) (v : Vanishes m k D)
    (le : i≤k) : ¬p∣(D-1).choose i := by
  induction i with
  | zero => rw [Nat.choose_zero_right];exact hp.not_dvd_one
  | succ i ih =>
    have both := dvd_trans dv (v _ (by omega) le)
    have eq : D.choose (i+1)=(D-1).choose i+(D-1).choose (i+1) := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hd] using Nat.choose_succ_succ (D-1) i
    rw [eq] at both
    intro bad
    exact ih (by omega) ((Nat.dvd_add_left bad).mp both)

def Costs (m k D : ℕ) := ∀ p : ℕ, p.Prime → p∣m →
    m.factorization p + p.log k ≤ D.factorization p

theorem requires (hm : 0<m) (hd : 0<D) (hk : 0<k)
    (v : Vanishes m k D) : Costs m k D := by
  intro p hp dv
  let t := p.log k
  have le : p^t≤k := Nat.pow_log_le_self p hk.ne'
  have pos : 0<p^t := Nat.pow_pos hp.pos
  have clean := hp.coprime_iff_not_dvd.mpr (previous hd hp dv v
    (show p^t-1≤k by omega))
  have a : p^m.factorization p∣D.choose (p^t) :=
    dvd_trans ((hp.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl) (v _ pos le)
  apply (hp.pow_dvd_iff_le_factorization hd.ne').mp
  apply (clean.pow_left _).dvd_of_dvd_mul_right
  rw [marked hd pos,pow_add]
  exact mul_dvd_mul a (dvd_refl _)

theorem below_log (hp : p.Prime) (hi : 0 < i) (le : i≤k) :
    i.factorization p≤p.log k :=
  (Nat.le_log_iff_pow_le hp.one_lt (by omega : k≠0)).mpr
    ((Nat.le_of_dvd hi ((hp.pow_dvd_iff_le_factorization hi.ne').mpr le_rfl)).trans le)

theorem enough (hm : 0<m) (hd : 0<D) (v : Costs m k D) : Vanishes m k D := by
  intro i hi le
  by_cases z : D.choose i=0
  · rw [z];exact dvd_zero _
  rw [←Nat.factorization_le_iff_dvd hm.ne' z]
  intro p
  by_cases prime : p.Prime
  · by_cases dv : p∣m
    · have low := v p prime dv
      have paid := below_log prime hi le
      have mul := marked hd hi
      have non : (D-1).choose (i-1)≠0 := by
        intro miss
        rw [miss,mul_zero] at mul
        exact (mul_ne_zero z hi.ne') mul.symm
      have e := congrArg (fun n : ℕ => n.factorization p) mul
      simp only [Nat.factorization_mul hd.ne' non,Nat.factorization_mul z hi.ne',
        Finsupp.add_apply] at e
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd dv];exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ prime];exact Nat.zero_le _

theorem costs_iff (hm : 0<m) (hd : 0<D) (hk : 0<k) :
    Vanishes m k D ↔ Costs m k D :=
  ⟨requires hm hd hk,enough hm hd⟩

end Window.Periods
