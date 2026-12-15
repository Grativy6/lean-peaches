import Table

/-! If a period is already known, only its prime divisors can
label a whole answer class. Testing all primes on a truncated first
block is a different operation. -/
namespace PrimeWorkshop.Small

variable {A : Type*} {f : ℕ → A} {q L : ℕ}

def blockTest (L q : ℕ) (f : ℕ → A) :=
  ∀ x < L, ∀ z < L, f z ≠ f x →
    ∃ p, small q p ∧ p ∣ L ∧ rem p z ≠ rem p x ∧
      ∀ y < L, f y = f x → rem p y = rem p x

theorem period_test [Fintype A] (hL : 0 < L) (h : ∀ n, f (n%L) = f n)
    (bound : Fintype.card A ≤ q) :
    safe Nat.Prime f ↔ blockTest L q f := by
  rw [classify bound]
  constructor
  · intro old x _ z _ ne
    obtain ⟨p,smallP,diff,all⟩ := old x z ne
    have repeat' : f (x+L) = f x := by
      exact (h _).symm.trans (by rw [Nat.add_mod_right,h])
    have eq : x ≡ x+L [MOD p] := (all _ repeat').symm
    have dv := (Nat.modEq_iff_dvd' (show x ≤ x+L by omega)).mp eq
    exact ⟨p,smallP,by simpa using dv,diff,fun y _ ↦ all y⟩
  · intro test x z ne
    obtain ⟨p,sp,d,sep,fixed⟩ := test (x%L) (Nat.mod_lt _ hL) (z%L) (Nat.mod_lt _ hL)
      (by rwa [h,h])
    have rest (n : ℕ) : rem p (n%L) = rem p n := Nat.mod_mod_of_dvd n d
    rw [rest,rest] at sep
    refine ⟨p,sp,sep,?_⟩
    intro y eq
    have step := fixed (y%L) (Nat.mod_lt _ hL) (by rwa [h,h])
    rwa [rest,rest] at step

def paint (n : ℕ) := match n%6 with
  | 0 | 5 => 0
  | 1 | 4 => 1
  | 2 => 2
  | _ => 3

theorem seam :
    same Nat.Prime [5,6] [5,6,7] ∧ ¬ agree paint [5,6] [5,6,7] := by
  constructor
  · refine ⟨by simp,?_⟩
    intro p hp r
    have no : ¬ common (rem p) [5,6] r := by
      intro g
      have eq : 5 ≡ 6 [MOD p] := (g 5 (by simp)).trans (g 6 (by simp)).symm
      have d : p ∣ 1 := (Nat.modEq_iff_dvd' (show 5 ≤ 6 by decide)).mp eq
      exact hp.ne_one (Nat.eq_one_of_dvd_one d)
    exact iff_of_false no (fun e ↦ no (fun x hx ↦ e _ (by simp at hx ⊢;tauto)))
  · intro a
    have one := (a.2 0).mp (by simp [common,paint]) 7 (by simp)
    revert one
    decide +kernel

theorem wave68 :
    same Nat.Prime [54,62] [54,62,68] ∧
    ¬ agree (fun x ↦ PrimeTest.wave x % 3) [54,62] [54,62,68] := by
  constructor
  · refine ⟨by simp,?_⟩
    intro p hp r
    simp only [common,rem,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    constructor
    · rintro ⟨a,b⟩
      have d : p ∣ 8 := (Nat.modEq_iff_dvd' (show 54 ≤ 62 by decide)).mp (a.trans b.symm)
      have d2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 from d)
      have e := (Nat.prime_two.eq_one_or_self_of_dvd p d2).resolve_left hp.ne_one
      subst p
      exact ⟨a,b,(by decide : 68%2=54%2).trans a⟩
    · exact fun h ↦ ⟨h.1,h.2.1⟩
  · intro a
    have h := (a.2 2).mp (by simp [common,PrimeTest.wave]) 68 (by simp)
    revert h
    decide +kernel

#print axioms period_test
#print axioms seam
#print axioms wave68
end PrimeWorkshop.Small
