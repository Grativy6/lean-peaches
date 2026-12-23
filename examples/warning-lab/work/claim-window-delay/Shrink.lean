import FirstHit
import ForcedPair

noncomputable section
namespace Window.Delay
open Stripes Polynomial Finset Window.Settling

theorem decreasing {d e : ℕ} (k : ℕ) (le : d≤e) : available k e ≤ available k d := by
  induction e,le using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => exact (descending k i).trans ih

theorem signed_model (k : ℕ) :
    segment k k = C ((-1:ℤ)^k)*cleared k := by
  refine interpolate _ _ (cleared_degree k).2.le ?_
  intro i h
  rw [cleared_at,Window.K.saturated _ _ h]
  push_cast
  rfl

theorem sign_unit (k : ℕ) : Layer (C ((-1:ℤ)^k)) 0 0 := by
  refine ⟨C ((-1:ℤ)^k),by simp,?_,?_⟩
  · simp
  · rw [Polynomial.map_C,natDegree_C]

theorem unified (k d r : ℕ) :
    degree2 (onDisk r d (segment k k)) = room k d r := by
  rw [signed_model,disk_mul,show onDisk r d (C ((-1:ℤ)^k))=C ((-1:ℤ)^k) by simp [onDisk]]
  obtain ⟨v,q⟩ := degree2_spec (disk_nonzero k d r)
  exact ((sign_unit k).mul q).degree.trans (Nat.zero_add _)

def drop (k d r : ℕ) := loss (segment k k) r d

theorem conservation (k d r : ℕ) :
    room k (d+1) r + room k (d+1) (r+2^d) + drop k d r = room k d r := by
  rw [drop,loss,unified,unified,unified]
  exact Nat.add_sub_of_le (trade k d r)

theorem level_balance (k d : ℕ) :
    available k (d+1) + (∑ r∈range (2^d), drop k d r) = available k d := by
  rw [available,pow_succ,mul_two,sum_range_add,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [Nat.add_comm (2^d) r]
  exact conservation k d r

theorem single_drop {r d k : ℕ} (sm : r<2^d) (hit : loss (segment k k) r d=2) :
    available k (d+1) + 2 ≤ available k d := by
  have e : drop k d r ≤ ∑ i∈range (2^d), drop k d i :=
    single_le_sum (f:=drop k d) (fun _ _ => Nat.zero_le _) (mem_range.mpr sm)
  exact (Nat.add_le_add_left (show 2≤_ from (show drop k d r=2 from hit) ▸ e) _).trans_eq
    (level_balance k d)

end Window.Delay
