import FollowUp

/- A yes/no test reads both clocks. Its deviation from a dyadic
   probability is constrained by the weight still held at a deadline. -/
noncomputable section
namespace Ballot
open Pattern Flow Moving FollowUp Finset
abbrev Test := ℕ → ℕ → Bool

def votes (p : Test) (r : ℕ) :=
  ∑ f ∈ range (r+1), if p r f then ways r f else 0

def numerator (p : Test) (n : ℕ) := ∑ r ∈ range (n+1), votes p r

def subtotal (p : Test) (w : Rates) (n H : ℕ) :=
  ∑ r ∈ range (n+1), (votes p r:ℝ)*w H r

def rate (p : Test) (w : Rates) (n : ℕ) := subtotal p w n n

variable {w : Rates} {n H : ℕ}

theorem clocks (p : Test) (w : Rates) (n : ℕ) :
    rate p w n = ∑ r ∈ range (n+1), ∑ f ∈ range (r+1),
      if p r f then cell w n r f else 0 := by
  unfold rate subtotal
  apply sum_congr rfl
  intro i _
  rw [votes,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro f _
  cases p i f <;> simp [cell]

theorem up_to (p : Test) (r : ℕ) : votes p r ≤ size r := by
  rw [← rows]
  apply sum_le_sum
  intro i _
  split <;> omega

theorem full (p : Test) (n : ℕ) : numerator p n ≤ 2^n := by
  rw [← total]
  exact sum_le_sum (fun r _ => up_to p r)

theorem known (h : Law w) (l : n≤H) (p : Test) :
    0 ≤ subtotal p w n H ∧ subtotal p w n H ≤ held w n H := by
  refine ⟨sum_nonneg ?_,sum_le_sum ?_⟩
  · intro i g
    have v := mem_range.mp g
    exact mul_nonneg (Nat.cast_nonneg _) (h.nonneg _ _ (by omega))
  intro i g
  have v := mem_range.mp g
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (up_to p i)) (h.nonneg _ _ (by omega))

theorem account (h : Law w) (l : n≤H) (p : Test) :
    rate p w n = (numerator p n:ℝ)/2^n * changed w n H + subtotal p w n H := by
  rw [rate,subtotal,numerator,Nat.cast_sum,div_eq_mul_inv,sum_mul,sum_mul,subtotal,← sum_add_distrib]
  apply sum_congr rfl
  intro i g
  have v := equal_release h l (Nat.le_of_lt_succ (mem_range.mp g))
  rw [fair,div_pow,one_pow,one_div] at v
  rw [show w n i=(2^n:ℝ)⁻¹ * changed w n H + w H i by linarith]
  ring

theorem grid (h : Law w) (f : live w) (p : Test) (n : ℕ) :
    rate p w n = (numerator p n:ℝ) / 2^n := by
  rw [rate,subtotal,numerator,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i g
  rw [uniform h f n i (Nat.le_of_lt_succ (mem_range.mp g)),fair,div_pow,one_pow,one_div]

theorem interval (h : Law w) (l : n≤H) (p : Test) :
    let q := (numerator p n:ℝ)/2^n
    let d := held w n H
    q*(1-d) ≤ rate p w n ∧ rate p w n ≤ q*(1-d)+d := by
  rw [account h l,changed]
  obtain ⟨a,b⟩ := known h l p
  exact ⟨le_add_of_nonneg_right a,add_le_add_right b _⟩

def by_row (pick : ℕ → Bool) : Test := fun r _ => pick r

theorem column (pick : ℕ → Bool) (r) :
    votes (by_row pick) r = if pick r then size r else 0 := by
  cases e : pick r <;> simp [votes,by_row,e,rows]

theorem selected (pick : ℕ → Bool) (n : ℕ) :
    numerator (by_row pick) n=∑ i ∈ range (n+1), if pick i then size i else 0 := by
  unfold numerator
  exact sum_congr rfl (fun r _ => column pick r)

end Ballot
