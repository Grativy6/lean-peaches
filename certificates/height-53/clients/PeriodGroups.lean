import clients.TwoListPrice

/-! Exact periodic majorants for the two signed primitives.
The lists can be regrouped if their sorted integer entries agree. -/
namespace CleanPeaches.PeriodGroups
open ListRow Finset HeightTen

def checkPeriod (p : ℕ) : Terms → Bool
  | [] => true
  | (d,_)::l => decide (d ∣ p) && checkPeriod p l

theorem period {l : Terms} {p : ℕ} (h : checkPeriod p l = true) (k : ℕ) :
    amount l (k+p) = amount l k := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨d,b⟩ := v
    simp only [checkPeriod,Bool.and_eq_true,decide_eq_true_eq] at h
    have m : (k+p+1)%d = (k+1)%d := by
      rw [Nat.add_right_comm,←Nat.mod_mod_of_dvd _ h.1,Nat.add_mod_right,
        Nat.mod_mod_of_dvd _ h.1]
    rw [amount,amount,ih h.2,tooth,tooth,m]

structure Group where
  plus : Terms
  minus : Terms
  add : ℕ
  sub : ℕ
  p : ℕ
  cap : ℕ
  deriving Repr

namespace Group

def left (g : Group) (k : ℕ) := amount g.plus k + g.add
def right (g : Group) (k : ℕ) := amount g.minus k + g.sub
def mag (g : Group) (k : ℕ) := FiniteRadius.gap (g.left k) (g.right k)
def tally (g : Group) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally g n + g.mag n

def valid (R : ℕ) (g : Group) : Prop :=
  0 < g.p ∧ g.p ≤ R ∧ checkPeriod g.p g.plus = true ∧
  checkPeriod g.p g.minus = true ∧ g.tally g.p ≤ g.p*g.cap

instance (R : ℕ) (g : Group) : Decidable (g.valid R) := by unfold valid; infer_instance

theorem wraps {R : ℕ} {g : Group} (h : g.valid R) (k : ℕ) :
    g.mag (k+g.p) = g.mag k := by
  unfold mag left right
  rw [period h.2.2.1,period h.2.2.2.1]

def block (g : Group) (s n : ℕ) := ∑ i ∈ range n, g.mag (s+i)

theorem complete {R : ℕ} {g : Group} (h : g.valid R) (s : ℕ) :
    g.block s g.p ≤ g.p*g.cap := by
  induction s with
  | zero =>
    have init (n : ℕ) : g.block 0 n = g.tally n := by
      induction n with
      | zero => simp [block,tally]
      | succ n ih => unfold block at *;rw [sum_range_succ,tally,ih,zero_add]
    exact (init _).trans_le h.2.2.2.2
  | succ s ih =>
    have shift := sum_range_succ' (fun i ↦ g.mag (s+i)) g.p
    rw [sum_range_succ,wraps h,add_zero] at shift
    have eq := Nat.add_right_cancel shift
    unfold block at *
    simpa only [show ∀ i : ℕ, s+1+i = s+(i+1) by intros;omega,← eq] using ih

theorem total {R : ℕ} {g : Group} (h : g.valid R) (s n : ℕ) :
    g.block s n ≤ (n+R)*g.cap := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases le_or_gt g.p n with le|small
    · have hp := h.1
      have d := ih (n-g.p) (by omega) (s+g.p)
      have cut : g.block s n = g.block s g.p + g.block (s+g.p) (n-g.p) := by
        unfold block
        conv_lhs => rw [← Nat.add_sub_of_le le,sum_range_add]
        simp only [Nat.add_assoc]
      rw [cut]
      apply (Nat.add_le_add (complete h s) d).trans_eq
      rw [← Nat.add_mul]
      congr 1
      omega
    have inc : g.block s n ≤ g.block s g.p := sum_le_sum_of_subset (range_mono small.le)
    exact (inc.trans (complete h s)).trans
      (Nat.mul_le_mul_right _ (h.2.1.trans (Nat.le_add_left ..)))

end Group
end CleanPeaches.PeriodGroups
