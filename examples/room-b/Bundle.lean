import Pairing

/- Superpose zero-sum exchanges in one cell. This permits every
   allocation of its whole cases that passes the local sum check. -/
noncomputable section
namespace Bundle
open GapWord Pattern Flow Hidden Tilt Masks Finset Pairing

def group (z : Word) := fibre z.length (GapWord.last z) (changes z)

theorem inside (z : Word) : z ∈ group z := (member _ _ _ _).mpr ⟨rfl,rfl,rfl⟩

theorem size (z : Word) : (group z).card=ways (GapWord.last z) (changes z) :=
  number _ _ _ (in_range z)

theorem belongs {u z : Word} (e : u∈group z) :
    u.length=z.length ∧ GapWord.last u=GapWord.last z ∧ changes u=changes z :=
  (member _ _ _ _).mp e

theorem same {u z : Word} (e : u∈group z) : group u=group z := by
  obtain ⟨l,r,f⟩ := belongs e
  rw [group,l,r,f];rfl

def shift (z : Word) (y : Word → ℝ) (u : Word) :=
  ∑ p∈group z, (1-y p)*bias p z u

variable {z : Word} {y : Word → ℝ}

theorem past (z : Word) (y : Word → ℝ) (u : Word) (l : u.length≤z.length) :
    shift z y u=0 := by
  refine sum_eq_zero fun p h => ?_
  have eq := (belongs h).1
  rw [untouched p z eq u (l.trans_eq eq.symm),mul_zero]

theorem step (ok : valid (group z) y) (d : Bool) (u : Word) :
    shift z y (d::u) = shift z y u +
      sign d * (if u∈group z then 1-y u else 0) := by
  have bal : (∑ p∈group z, (1-y p))=0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,ok.2,sub_self]
  have unit : (∑ p∈group z, (1-y p)*spike p u) = if u∈group z then 1-y u else 0 := by
    simp [spike]
  unfold shift
  simp only [bias,mul_add,sum_add_distrib]
  congr 1
  simp_rw [mul_left_comm (1-y _) (sign d)]
  rw [← mul_sum]
  simp only [mul_sub,sum_sub_distrib,unit,← sum_mul,bal,zero_mul,sub_zero]

theorem range (ok : valid (group z) y) (u : Word) :
    shift z y u = -1 ∨ shift z y u = 0 ∨ shift z y u = 1 := by
  induction u with
  | nil => exact .inr (.inl (past z y [] (Nat.zero_le _)))
  | cons d u ih =>
    rw [step ok]
    by_cases e : u∈group z
    · rw [ite_eq_left e,past z y u (belongs e).1.le]
      cases d <;> rcases ok.1 u e with f|f|f <;> rw [f] <;> norm_num [sign]
    simpa only [ite_eq_right e,mul_zero,add_zero] using ih

theorem unseen (z : Word) (y : Word → ℝ) (n r f : ℕ) (l : r≤n) :
    (∑ u ∈ fibre n r f, shift z y u)=0 := by
  unfold shift
  rw [sum_comm]
  refine sum_eq_zero fun p h => ?_
  obtain ⟨g,i,j⟩ := belongs h
  rw [← mul_sum,invisible p z g (Prod.ext i j) _ _ _ l,mul_zero]

end Bundle
