import QuietShare

/- Post hoc comparison ONLY. No law above this file imports the
   measurement. CODATA 2022 inverse value minus 137, within one
   quoted standard uncertainty. The candidate and rule below were
   chosen after seeing the band. -/
noncomputable section
namespace Comparison
open Pattern Flow Moving Settlement Ballot QuietShare FollowUp

def inside (q : ℝ) := 35999156/1000000000 ≤ q ∧ q ≤ 35999198/1000000000
def floorShare : ℝ := 470093/123392578125

theorem arithmetic {m : ℕ} {d q : ℝ} (l : d≤1) (hit : inside q)
    (a : (m:ℝ)/65536*(1-d) ≤ q) (b : q ≤ (m:ℝ)/65536*(1-d)+d) :
    floorShare ≤ d := by
  unfold inside at hit
  unfold floorShare
  by_cases e : m≤2359
  · have v : (m:ℝ)≤2359 := by exact_mod_cast e
    have w := mul_le_mul_of_nonneg_right v (show 0≤1-d by linarith)
    linarith
  have v : (2360:ℝ)≤m := by exact_mod_cast (show 2360≤m by omega)
  have w := mul_le_mul_of_nonneg_right v (show 0≤1-d by linarith)
  linarith

/-- Every later deadline has to leave at least this much of the
    original weight on histories with no further change. -/
theorem necessary {w : Rates} (h : Law w) (p : Test) (hit : inside (rate p w 16))
    (H : ℕ) (l : 16≤H) : floorShare ≤ held w 16 H := by
  obtain ⟨a,b⟩ := interval h l p
  norm_num at a b
  exact arithmetic (m:=numerator p 16) (bounded h l).2 hit a b

theorem no_live_fit {w : Rates} (h : Law w) (f : live w) (p : Test) :
    ¬ inside (rate p w 16) := by
  intro hit
  rw [Ballot.grid h f,show (2:ℝ)^16=65536 by norm_num] at hit
  have impossible := arithmetic (m:=numerator p 16) (d:=0) (by norm_num)
    hit (by simp) (by simp)
  norm_num [floorShare] at impossible

def pick (r : ℕ) : Bool := decide (r ∈ ([0,2,3,5,6,9,12] : List ℕ))
def tuned := Parking.blend 0 floorShare

theorem selected_count : numerator (by_row pick) 16=2359 := by
  rw [selected]
  norm_num [Finset.sum_range_succ,pick,size]

theorem calibrated : Law tuned ∧ (∀ n r, r≤n → 0<tuned n r) ∧
    inside (rate (by_row pick) tuned 16) := by
  refine ⟨Parking.legal 0 (by norm_num [floorShare]) (by norm_num [floorShare]),
    fun n r p => Parking.full _ (by norm_num [floorShare]) (by norm_num [floorShare]) p,?_⟩
  rw [tuned,vote,selected_count]
  norm_num [inside,by_row,pick,floorShare]

/-- A single law reaches the lower edge of the benchmark and the
    waiting weight gets arbitrarily close to the universal bound. -/
theorem sharp {ε : ℝ} (p : 0<ε) :
    ∃ H, 16≤H ∧ floorShare ≤ held tuned 16 H ∧ held tuned 16 H < floorShare+ε := by
  obtain ⟨H,l,g⟩ := approach (x:=floorShare) (by norm_num [floorShare]) 16 p
  exact ⟨H,l,necessary calibrated.1 _ calibrated.2.2 H l,g⟩

end Comparison
