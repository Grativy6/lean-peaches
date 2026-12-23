import Rounding
import SquareAverage
noncomputable section
namespace Window.PowerGap
open Finset Window.Beyond.Filtering

variable {n k d j X Y z E a b : ℕ}

def readings (n k d X Y : ℕ) := ∑ j∈Ico X Y, (occurs ((n-k)/j) (blocks n k j) d:ℚ)

def regular (n k X Y z E : ℕ) := ∀ d, 1≤d → d≤z^2 →
  stable n d X Y E k ∧ stable (n-k) d X Y E k

theorem one_error (cut : k≤n) (pd : 0<d) (pj : 0<j) :
    2*((occurs ((n-k)/j) (blocks n k j) d:ℚ)-(k:ℚ)/j/d) =
      bias (n-k) d j-bias n d j := by
  have hit := interval_count ((n-k)/j) (blocks n k j) d
  rw [blocks_eq, Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm j d] at hit
  have eq := congrArg (Nat.cast (R:=ℚ)) hit
  rw [Nat.cast_add] at eq
  rw [bias,bias,rem,rem,Nat.cast_sub cut,←eq]
  field_simp
  ring

theorem pooled_error (cut : k≤n) (lo : 0<X) (reg : regular n k X Y z E)
    (pd : 0<d) (small : d≤z^2) :
    (E:ℚ)*|readings n k d X Y - ideal k X Y/d| ≤ k := by
  have eq : 2*(readings n k d X Y - ideal k X Y/d) =
      (∑ j∈Ico X Y,bias (n-k) d j) - ∑ j∈Ico X Y,bias n d j := by
    rw [readings,ideal,sum_div,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j hj => one_error cut pd (lo.trans_le (mem_Ico.mp hj).1)
  obtain ⟨u,v⟩ := reg _ pd small
  unfold stable at u v
  have r : (E:ℚ) * |2*(readings n k d X Y - ideal k X Y/d)| ≤ k+(k:ℚ) := by
    rw [eq]; exact (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)).trans
      (by rw [mul_add];exact add_le_add v u)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℚ)<2)] at r
  linarith

def blockScore (n k X Y z : ℕ) :=
  ∑ j∈Ico X Y, ∑ r∈Ioc ((n-k)/j) (n/j), probe z r^2

def weighted (n k X Y z a b : ℕ) : ℚ :=
  readings n k (a.lcm b) X Y * (a*weight z a*(b*weight z b))

theorem slice_score (n k j z : ℕ) :
    ∑ r∈Ioc ((n-k)/j) (n/j), probe z r^2 =
      ∑ a∈Icc 1 z, ∑ b∈Icc 1 z, (occurs ((n-k)/j) (blocks n k j) (a.lcm b):ℚ) *
          (a*weight z a*(b*weight z b)) := by
  have each (r : ℕ) : probe z r ^ 2 = ∑ a∈Icc 1 z,∑ b∈Icc 1 z,part z r a*part z r b := by
    rw [pow_two,probe,sum_mul]
    exact sum_congr rfl fun _ _ => by rw [mul_sum];rfl
  simp_rw [each]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact (by simpa only [blocks_eq] using (piece z ((n-k)/j) (blocks n k j) a b))

theorem collect (n k X Y z : ℕ) :
    blockScore n k X Y z = ∑ a∈Icc 1 z, ∑ b∈Icc 1 z,weighted n k X Y z a b := by
  unfold blockScore
  simp_rw [slice_score]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [weighted,readings,sum_mul]

end Window.PowerGap
