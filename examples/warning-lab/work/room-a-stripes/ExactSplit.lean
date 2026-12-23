import StripeRule
import StripeInterpolation

noncomputable section
namespace Stripes
open Polynomial

/-- The exact drop in normalized degree at one binary split. -/
def loss (P : ℤ[X]) (a d : ℕ) : ℕ :=
    degree2 (onDisk a d P) -
      (degree2 (onDisk a (d+1) P) + degree2 (onDisk (a+2^d) (d+1) P))

theorem loss_le {a d : ℕ} (P : ℤ[X]) (low : a < 2^d) : loss P a d ≤ gap P := by
  apply le_trans _ (along P _ _ low)
  apply lost_at
  unfold SplitAt loss
  have t := split P a d
  omega

theorem linear_exact (a d j : ℕ) (low : a < 2^d) :
    degree2 (onDisk a d (pole j)) =
      degree2 (onDisk a (d+1) (pole j)) + degree2 (onDisk (a+2^d) (d+1) (pole j)) := by
  have h := loss_le (pole j) low
  have deg := ordinary_bound (pole j)
  have roots : (points (pole j)).card = 1 := by
    rw [points,pole,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,roots_X_sub_C]
    simp
  unfold gap loss at h
  rw [roots] at h
  rw [show (pole j).natDegree=1 from natDegree_X_sub_C _] at deg
  have t := split (pole j) a d
  omega

theorem product_degree (P Q : ℤ[X]) (p : P ≠ 0) (q : Q ≠ 0) :
    degree2 (P*Q) = degree2 P + degree2 Q := by
  obtain ⟨_,A⟩ := degree2_spec p
  obtain ⟨_,B⟩ := degree2_spec q
  exact (A.mul B).degree

theorem segment_nonzero (k n : ℕ) : segment k n ≠ 0 := by
  have e : (segment k n).eval ((0:ℕ):ℤ) ≠ 0 := by
    rw [segment_at _ _ _ (Nat.zero_le _)]
    simp [w,Nat.factorial_ne_zero]
  intro z
  exact e (by simp [z])

theorem beyond {k n : ℕ} (h : k ≤ n) (a d : ℕ) :
    degree2 (onDisk a d (segment k (n+1))) =
      degree2 (onDisk a d (pole (n+1))) + degree2 (onDisk a d (segment k n)) := by
  have zero : w k (n+1) = 0 := by simp [w,Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le h)]
  rw [segment_next,zero,map_zero,zero_mul,add_zero,disk_mul]
  exact product_degree _ _ (disk_nonzero (monic_X_sub_C _).ne_zero _ _)
    (disk_nonzero (segment_nonzero k n) a d)

theorem same_step {k a d n : ℕ} (low : a < 2^d)
    (p : Ready k a d n ∧ Ready k a (d+1) n ∧ Ready k (a+2^d) (d+1) n ∨ k ≤ n) :
    loss (segment k (n+1)) a d = loss (segment k n) a d := by
  have lin := linear_exact a d (n+1) low
  unfold loss
  rcases p with ⟨l,m,r⟩|h
  · rw [(continue_step l).2,(continue_step m).2,(continue_step r).2]
    omega
  · rw [beyond h,beyond h,beyond h]
    omega

/-- The cutoff can also exceed k. Extra zero weights append linear
    factors which contribute the same total degree on both sides. -/
theorem exact_loss {k a d n : ℕ} (low : a < 2^d)
    (p : Ready k a d n) (l : Ready k a (d+1) n) (r : Ready k (a+2^d) (d+1) n) :
    loss (segment k k) a d = loss (segment k n) a d := by
  rcases le_total k n with h|h
  · clear p l r
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ i h ih => exact ih.trans (same_step low (Or.inr h)).symm
  · have go (m : ℕ) (le : n ≤ m) :
        Ready k a d m ∧ Ready k a (d+1) m ∧ Ready k (a+2^d) (d+1) m ∧
        loss (segment k m) a d = loss (segment k n) a d := by
      induction m,le using Nat.le_induction with
      | base => exact ⟨p,l,r,rfl⟩
      | succ i _ ih =>
        obtain ⟨P,L,R,H⟩ := ih
        exact ⟨(continue_step P).1,(continue_step L).1,(continue_step R).1,
          (same_step low (Or.inl ⟨P,L,R⟩)).trans H⟩
    exact (go k h).2.2.2

end Stripes
