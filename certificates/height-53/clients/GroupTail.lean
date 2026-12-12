import clients.GroupPlan

/-! Transfer a periodic average bound to the infinite weighted tail.
The margin stored at step m is the part of the prefix allowance not
yet spent. Its weight decreases at each step. -/
noncomputable section
namespace CleanPeaches.PeriodTail
open Finset SecondRow

def fee (t : ℝ) := 1 / (t*(t+1))

def credit (t M x : ℝ) := M/t + x * fee t

theorem step {t M x y z : ℝ} (tp : 0 < t) (yp : 0 ≤ y) (eq : y = x + M - z) :
    z*fee t + credit (t+1) M y ≤ credit t M x := by
  have move : fee (t+1) ≤ fee t := by
    apply one_div_le_one_div_of_le (by positivity : 0 < t*(t+1))
    nlinarith
  have ticket : M * fee t + M/(t+1) = M/t := by
    unfold fee
    field_simp
    ring
  unfold credit
  linarith only [mul_le_mul_of_nonneg_left move yp,ticket,congrArg (fun w ↦ w*fee t) eq]

theorem tail {f z : ℕ → ℝ} {T : ℕ} {M R : ℝ} (mp : 0 ≤ M)
    (allowed : ∀ m : ℕ, (∑ i ∈ range m, z i) ≤ ((m:ℝ)+R)*M)
    (next : ∀ i : ℕ, f (T+i+1) ≤ f (T+i) + z i * fee (((T+i:ℕ):ℝ)+1))
    {n : ℕ} (le : T ≤ n) :
    f n ≤ f T + credit ((T:ℝ)+1) M (R*M) := by
  let slack (m : ℕ) := ((m:ℝ)+R)*M - ∑ i ∈ range m, z i
  have nn (m : ℕ) : 0 ≤ slack m := sub_nonneg.mpr (allowed m)
  have h (m : ℕ) :
      f (T+m) + credit (((T+m:ℕ):ℝ)+1) M (slack m) ≤ f T + credit ((T:ℝ)+1) M (R*M) := by
    induction m with
    | zero => simp [slack]
    | succ m ih =>
      have eq : slack (m+1) = slack m + M - z m := by
        unfold slack
        rw [sum_range_succ,Nat.cast_add_one]
        ring
      have up := step (by positivity : 0 < ((T+m:ℕ):ℝ)+1) (nn _) eq
      rw [← Nat.add_assoc,Nat.cast_add_one]
      linarith only [ih,up,next m]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  have cash : 0 ≤ credit (((T+m:ℕ):ℝ)+1) M (slack m) := by
    have avail := nn m
    unfold credit fee
    positivity
  exact (le_add_of_nonneg_right cash).trans (h m)

theorem cost {P Q : ℕ → ℚ} {a M R : ℝ} {T n : ℕ} (ap : 0 < a) (large : a^2 ≤ T)
    (mp : 0 ≤ M)
    (allowed : ∀ m : ℕ, (∑ i ∈ range m,
      (|(P (T+1+i):ℝ)| + 2 * |(Q (T+1+i):ℝ)|)) ≤ ((m:ℝ)+R)*M)
    (le : T ≤ n) :
    total P Q a n ≤ total P Q a T + credit ((T:ℝ)+1) (M/a) (R*(M/a)) := by
  let z (i : ℕ) := (|(P (T+1+i):ℝ)| + 2 * |(Q (T+1+i):ℝ)|)/a
  apply tail (z:=z) (div_nonneg mp ap.le) _ _ le
  · intro m
    unfold z
    rw [←sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (allowed m) ap.le
  intro i
  have l : a^2 ≤ ((T+i:ℕ):ℝ)+1 := large.trans (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i])
  have cap := outer_cell ap l (le_refl |(P (T+i+1):ℝ)|) (le_refl |(Q (T+i+1):ℝ)|)
  unfold z total fee
  rw [sum_range_succ,Nat.add_right_comm T 1 i,mul_one_div]
  exact add_le_add_right cap _

end CleanPeaches.PeriodTail
