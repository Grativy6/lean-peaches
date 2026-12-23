import SquarefreePrice
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import WeightCost
import Spacing
noncomputable section
namespace Window.BlockPrice.Sieve
open Window.PowerGap Window.Beyond Window.Beyond.Filtering Finset ArithmeticFunction

def factor (n : ℕ) : ℕ := if 2∣n then 2 else 1

theorem split {m n : ℕ} (h : m.Coprime n) : factor (m*n)=factor m*factor n := by
  have x : ¬(2∣m ∧ 2∣n) := by
    rintro ⟨a,b⟩
    have := Nat.dvd_gcd a b
    rw [h.gcd_eq_one] at this
    contradiction
  unfold factor
  simp only [Nat.prime_two.dvd_mul]
  split_ifs <;> first | rfl | tauto

theorem factor_sum (n : ℕ) (sf : Squarefree n) :
    (∑ d∈n.divisors,d) ≤ factor n*n.divisors.card*n.totient := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (sf.ne_zero rfl).elim
  | one => simp [factor]
  | prime_pow p e hp ep =>
    have ne := hp.ne_one
    have h := ((Nat.squarefree_pow_iff ne ep.ne').mp sf).2
    rw [h,pow_one,hp.divisors,Nat.totient_prime hp,
      sum_insert (by simp [Ne.symm ne]),sum_singleton,card_insert_of_notMem (by simp [Ne.symm ne]),
      card_singleton,factor]
    have two := hp.two_le
    split <;> omega
  | coprime a b _ _ h left right =>
    have prod := Nat.squarefree_mul h |>.mp sf
    rw [h.sum_divisors_mul,h.card_divisors_mul,Nat.totient_mul h,split h]
    exact (Nat.mul_le_mul (left prod.1) (right prod.2)).trans_eq (by ring)

theorem total_number (z : ℕ) (e : ℕ) (size : z<2^e) :
    (∑ i∈Icc 1 z,i.divisors.card) ≤ e*z := by
  have each (i : ℕ) (hi : i ∈ Icc 1 z) :
      i.divisors=(Icc 1 z).filter (fun d => d∣i) := by
    obtain ⟨pos,le⟩ := mem_Icc.mp hi
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 pos,(Nat.le_of_dvd pos h.1).trans le⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  have same : (∑ i∈Icc 1 z,i.divisors.card)=∑ d∈Icc 1 z,z/d := by
    calc
      _ = ∑ i∈Icc 1 z,((Icc 1 z).filter (fun d => d∣i)).card :=
        sum_congr rfl fun i hi => congrArg Finset.card (each i hi)
      _ = ∑ d∈Icc 1 z,((Icc 1 z).filter (fun i => d∣i)).card := by
        simp only [card_filter];rw [sum_comm]
      _ = _ := sum_congr rfl fun d _ => multiples z d
  rw [same]
  exact Window.FactorGap.harmonic size z

end Window.BlockPrice.Sieve
