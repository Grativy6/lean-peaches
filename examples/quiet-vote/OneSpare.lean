import Benchmark

/- Compare only after defining the one-spare-unit family. The unique
   fit within this family is an inverse design result. -/
noncomputable section
namespace OneSpare
open Pattern Flow Floor Reserve Units Single Ballot Comparison

def inRange (copies yes extra : ℕ) :=
  35999156*(65536*copies+1) ≤ 1000000000*(copies*yes+extra) ∧
  1000000000*(copies*yes+extra) ≤ 35999198*(65536*copies+1)

/-- Across all positive copy counts and all Yes/No tests of this
    form the benchmark leaves just one combination of counts. -/
theorem only_four {k m e : ℕ} (p : 0<k) (u : e≤1) :
    inRange k m e ↔ k=4 ∧ m=2359 ∧ e=1 := by
  unfold inRange
  constructor
  · intro b
    have eq : m=2359 := by
      by_cases l : m≤2358
      · have g := Nat.mul_le_mul_left k l
        rw [Nat.mul_comm k 2358] at g
        omega
      by_cases h : 2360≤m
      · have g := Nat.mul_le_mul_left k h
        rw [Nat.mul_comm k 2360] at g
        omega
      omega
    subst m
    rw [Nat.mul_comm k 2359] at b
    omega
  rintro ⟨rfl,rfl,rfl⟩
  decide

def extra (p : Test) : ℕ := if p 0 0 then 1 else 0

theorem receipt (p : Test) (k : ℕ) :
    (population 16 k:ℝ)*rate p (plan 16 k 0) 16 =
      (k:ℝ)*numerator p 16 + extra p := by
  have z : 0<(population 16 k:ℝ) := by unfold population;positivity
  have u := ordinary 16 k
  rw [plan,QuietShare.vote,mul_add]
  have q : (population 16 k:ℝ) * (vote 16 k*(if p 0 0 then 1 else 0)) = (extra p:ℝ) := by
    rw [← mul_assoc,vote,mul_one_div_cancel z.ne']
    unfold extra
    split <;> simp
  rw [q,← u,fair,div_pow,one_pow]
  ring

theorem all_ballots (p : Test) {k} (h : 0<k) :
    inside (rate p (plan 16 k 0) 16) ↔ k=4 ∧ numerator p 16=2359 ∧ p 0 0=true := by
  have l : extra p≤1 := by unfold extra;split <;> omega
  have e : extra p=1 ↔ p 0 0=true := by simp [extra]
  rw [← e,← only_four h l]
  have z : 0<(population 16 k:ℝ) := by unfold population;positivity
  have b := receipt p k
  have form : rate p (plan 16 k 0) 16 =
      ((k:ℝ)*numerator p 16 + (extra p:ℝ))/(population 16 k:ℝ) := by
    rw [eq_div_iff z.ne',mul_comm];exact b
  rw [inside,form,le_div_iff₀ z,div_le_iff₀ z]
  unfold population inRange
  norm_num
  constructor
  · rintro ⟨x,y⟩
    have a : (35999156:ℝ)*(65536*k+1) ≤ 1000000000*(k*numerator p 16+(extra p:ℝ)) := by linarith
    have b : (1000000000:ℝ)*(k*numerator p 16+(extra p:ℝ)) ≤ 35999198*(65536*k+1) := by linarith
    exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  rintro ⟨x,y⟩
  have a : (35999156:ℝ)*(65536*k+1) ≤ 1000000000*(k*numerator p 16+(extra p:ℝ)) := by exact_mod_cast x
  have b : (1000000000:ℝ)*(k*numerator p 16+(extra p:ℝ)) ≤ 35999198*(65536*k+1) := by exact_mod_cast y
  constructor <;> linarith

theorem example_hit :
    inside (rate (by_row pick) (plan 16 4 0) 16) ∧
    rate (by_row pick) (plan 16 4 0) 16 = 9437/262145 ∧
    floorShare < vote 16 4 := by
  refine ⟨(all_ballots _ (by decide)).mpr ⟨rfl,selected_count,by decide⟩,?_,?_⟩
  · rw [plan,QuietShare.vote,selected_count]
    norm_num [by_row,pick,vote,population]
  norm_num [floorShare,vote,population]

end OneSpare
