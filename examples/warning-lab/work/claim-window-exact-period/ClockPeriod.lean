import ColumnTest
namespace Window.Periods
open Finset Window.K

def surcharge (m k : ℕ) := ∏ p ∈ m.primeFactors, p^(p.log k)
def period (m k : ℕ) := if k=0 then 1 else m*surcharge m k
def voice (k D : ℕ) := D/(D.gcd (Nat.lcmUpto k))

variable {m k p D : ℕ}

theorem factor_pos (m k : ℕ) : 0<surcharge m k :=
  prod_pos (fun _ h => Nat.pow_pos (Nat.mem_primeFactors.mp h).1.pos)

theorem period_pos (hm : 0<m) (k : ℕ) : 0<period m k := by
  unfold period
  split
  · decide
  · exact Nat.mul_pos hm (factor_pos _ _)

theorem surcharge_at (m k p : ℕ) :
    (surcharge m k).factorization p=if p∈m.primeFactors then p.log k else 0 := by
  unfold surcharge
  rw [Nat.factorization_prod_apply (p:=p) (fun _ h =>
      (Nat.pow_pos (Nat.mem_primeFactors.mp h).1.pos).ne')]
  by_cases mem : p∈m.primeFactors
  · rw [ite_eq_left mem,sum_eq_single_of_mem p mem]
    · exact Nat.factorization_pow_self (Nat.mem_primeFactors.mp mem).1
    · intro q h ne
      rw [(Nat.mem_primeFactors.mp h).1.factorization_pow,Finsupp.single_apply]
      simp [ne]
  · rw [ite_eq_right mem]
    apply sum_eq_zero
    intro q h
    have ne : q≠p := by rintro rfl;contradiction
    rw [(Nat.mem_primeFactors.mp h).1.factorization_pow,Finsupp.single_apply]
    simp [ne]

theorem period_at (hm : 0<m) (hk : 0<k) (p : ℕ) :
    (period m k).factorization p=m.factorization p +
      if p∈m.primeFactors then p.log k else 0 := by
  rw [period,ite_eq_right hk.ne',Nat.factorization_mul hm.ne' (factor_pos m k).ne',
    Finsupp.add_apply,surcharge_at]

theorem period_dvd (hm : 0<m) (hk : 0<k) (hd : 0<D) :
    period m k ∣ D ↔ Costs m k D := by
  rw [←Nat.factorization_le_iff_dvd (period_pos hm _).ne' hd.ne']
  constructor
  · intro ok p hp h
    have e : p∈m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h,hm.ne'⟩
    simpa only [period_at hm hk,ite_eq_left e] using ok p
  · intro ok p
    rw [period_at hm hk]
    by_cases t : p∈m.primeFactors
    · rw [ite_eq_left t]
      exact ok p (Nat.mem_primeFactors.mp t).1 (Nat.mem_primeFactors.mp t).2.1
    rw [ite_eq_right t,add_zero]
    by_cases hp : p.Prime
    · have no : ¬p∣m := fun v => t (Nat.mem_primeFactors.mpr ⟨hp,v,hm.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd no];exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp];exact Nat.zero_le _

theorem all_moduli (m k D : ℕ) :
    Vanishes m k D ↔ period m k∣D := by
  by_cases z : k=0
  · subst k
    exact iff_of_true (fun i l h => by omega) (by simp [period])
  by_cases h : D=0
  · subst D
    exact iff_of_true (fun i l _ => by rw [Nat.choose_eq_zero_of_lt l];exact dvd_zero _) (dvd_zero _)
  by_cases empty : m=0
  · subst m
    have ne : ¬Vanishes 0 k D := by
      intro v
      have e := v 1 (by decide) (by omega)
      simp [h] at e
    simp [ne,period,z,h]
  exact (costs_iff (by omega) (by omega) (by omega)).trans
    (period_dvd (by omega) (by omega) (by omega)).symm

theorem exact_tail (m k D n : ℕ) : Tail m k D n ↔ period m k ∣ D :=
  (tail_iff ..).trans (all_moduli ..)

theorem window (m k D n : ℕ) : Run m k D n k ↔ period m k ∣ D :=
  (run_iff ..).trans (all_moduli ..)

theorem least (hm : 0<m) (k n : ℕ) :
    IsLeast {D | 0<D ∧ Tail m k D n} (period m k) :=
  ⟨⟨period_pos hm k,(exact_tail ..).mpr (dvd_refl _)⟩,
    fun _ h => Nat.le_of_dvd h.1 ((exact_tail ..).mp h.2)⟩

end Window.Periods
