import Multiplicity
noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Finset
variable {T : Type} [CommRing T]

def Zeros (F : ℤ[X]) (s : Finset T) := ∀ z ∈ s, aeval z F = 0

theorem flat {F A B : ℤ[X]} {m : ℕ} {z : T} (root : aeval z F = 0)
    (diag : Diagonal F m A B) : X^m ∣ around z A + C z * around z B := by
  rw [X_pow_dvd_iff]
  intro j lt
  rw [coeff_add,coeff_C_mul,around_coeff,around_coeff]
  obtain ⟨u,eq⟩ := diag j lt
  have a := congrArg (aeval z) eq
  rwa [map_add,map_mul,aeval_X,map_mul,root,zero_mul] at a

theorem wr_order {F A B : ℤ[X]} {m : ℕ} {z : T} (root : aeval z F = 0)
    (pos : 0<m) (diag : Diagonal F m A B) : X^(m-1) ∣ around z (wr A B) := by
  rw [wr_around,←wr_translate _ _ z]
  apply wr_flat
  rw [Nat.sub_add_cancel pos]
  exact flat root diag

-- At most one of the chosen roots can solve an additional linear equation.
variable [IsDomain T] [CharZero T]

theorem miss_one (s : Finset T) (a b : ℤ) (nz : b≠0) :
    ∃ t : Finset T, t ⊆ s ∧ s.card-1≤t.card ∧ ∀ z∈t, (a:T)+z*b ≠ 0 := by
  classical
  by_cases ex : ∃ z ∈ s, (a:T)+z*b=0
  · obtain ⟨z,hz,e⟩ := ex
    refine ⟨s.erase z,erase_subset _ _,(card_erase_of_mem hz).ge,?_⟩
    intro w hw eq
    have same := add_left_cancel (eq.trans e.symm)
    exact (mem_erase.mp hw).1 (mul_right_cancel₀ (by exact_mod_cast nz : (b:T)≠0) same)
  · exact ⟨s,Subset.rfl,Nat.sub_le _ _,fun z hz eq => ex ⟨z,hz,eq⟩⟩

omit [CharZero T] in
theorem forced_order {F A B : ℤ[X]} {m : ℕ} {z : T} (root : aeval z F=0)
    (diag : Diagonal F m A B) (p : B≠0) (w : wr A B=0)
    (other : (A.leadingCoeff:T)+z*B.leadingCoeff ≠ 0) :
    X^m ∣ around z B := by
  have e := congrArg (around z) (proportional p w)
  rw [around_mul,around_mul,around_const,around_const] at e
  have b := dvd_mul_of_dvd_right (flat root diag) (C (B.leadingCoeff:T))
  have r : C (B.leadingCoeff:T) * (around z A+C z * around z B) =
      C ((A.leadingCoeff:T)+z*(B.leadingCoeff:T))*around z B := by
    rw [mul_add,e,map_add,map_mul]
    ring
  rw [r] at b
  have no : ¬ X ∣ C ((A.leadingCoeff:T)+z*(B.leadingCoeff:T)) := by
    rw [X_dvd_iff,coeff_C_zero]
    exact other
  exact prime_X.pow_dvd_of_dvd_mul_left _ no b

theorem wr_ne {F A B : ℤ[X]} {m d : ℕ} {s : Finset T} (zeros : Zeros F s)
    (diag : Diagonal F m A B) (nonzero : A≠0 ∨ B≠0)
    (adeg : A.natDegree ≤ d) (bdeg : B.natDegree ≤ d)
    (short : d<(s.card-1)*m) : wr A B ≠ 0 := by
  intro w
  by_cases p : B=0
  · subst B
    have ne := nonzero.resolve_right (not_not.mpr rfl)
    have u : s.card*m ≤ A.natDegree := many ne s (fun z hz => by
      simpa [around] using flat (zeros z hz) diag)
    exact short.not_ge ((Nat.mul_le_mul_right m (Nat.sub_le _ _)).trans (u.trans adeg))
  obtain ⟨t,sub,large,other⟩ := miss_one s A.leadingCoeff B.leadingCoeff
    (leadingCoeff_ne_zero.mpr p)
  have u : t.card*m ≤ B.natDegree := many p t (fun z hz =>
    forced_order (zeros z (sub hz)) diag p w (other z hz))
  exact short.not_ge ((Nat.mul_le_mul_right m large).trans (u.trans bdeg))

-- A bound from an actual set of roots. The k roots are only used
-- through their count, and there is no assumption of infinitely many hits.
theorem witness {F A B : ℤ[X]} {m d b : ℕ} {s : Finset T}
    (zeros : Zeros F s) (pos : 0<m)
    (diag : Diagonal F m A B) (nonzero : A≠0 ∨ B≠0)
    (adeg : A.natDegree ≤ d) (bdeg : B.natDegree ≤ d)
    (short : d<(s.card-1)*m) (room : 2*d < s.card*(m-1)+b)
    (x y : ℤ) (out : F.eval x ≠ 0) :
    ∃ j ≤ b, (hasseDeriv j (A+C y*B)).eval x ≠ 0 := by
  by_contra! fail
  have ne := wr_ne zeros diag nonzero adeg bdeg short
  have away : (x:T) ∉ s := by
    intro mem
    have e := zeros _ mem
    rw [aeval_def,←eval_map] at e
    have u : ((F.eval x : ℤ):T) = 0 := by simpa using e
    exact out (by exact_mod_cast u)
  have u := extra ne s (fun z hz => wr_order (zeros z hz) pos diag) away (wr_bound x y b fail)
  have v := wr_degree A B
  omega

end Window.Slots
