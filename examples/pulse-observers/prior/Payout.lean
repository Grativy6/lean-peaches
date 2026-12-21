import Tracks

noncomputable section
namespace Payout
open Skip Tracks Reflow Leaky ExamplePrice Reset Ten Tubes Basket

/-- Pay three to open and the chosen closing cost, only if a release
    actually takes place. A skipped release costs zero. -/
def savedUnits (v : ℕ → ℝ) (m : Mask) (j : Bool) (t z : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if released m i (t i) (rawLevel m (Tracks.source j) t z i)
        then (65:ℝ)-tariff v i else 68

def funds (v : ℕ → ℝ) (m : Mask) (j : Bool) (t z : ℕ → ℝ) :=
  credits (savedUnits v m j t z) 16

theorem skipped_free {m : Mask} {i : ℕ} (no : off m i = true)
    (v : ℕ → ℝ) (j : Bool) (t z : ℕ → ℝ) : savedUnits v m j t z i = 68 := by
  simp [savedUnits,released,no]

theorem local_account {v : ℕ → ℝ} (hv : legal v) (m : Mask) (j : Bool) (t z : ℕ → ℝ)
    (i : ℕ) : 0 ≤ savedUnits v m j t z i ∧ savedUnits v m j t z i ≤ 68 := by
  unfold savedUnits tariff
  split
  · exact ⟨sub_nonneg.mpr (hv i).2,by linarith [cost_nonneg (v i)]⟩
  · norm_num

theorem credits_le {x y : ℕ → ℝ} {n : ℕ} (p : ∀ i, i < n → x i ≤ y i) :
    credits x n ≤ credits y n := by
  induction n with
  | zero => simp [credits]
  | succ n ih =>
    rw [credits,credits]
    exact mul_le_mul_of_nonneg_left (add_le_add (ih (fun i hi => p i (by omega)))
      (mul_le_mul_of_nonneg_right (p n (by omega)) Ten.price_pos.le)) Ten.speed_pos.le

def allFree := credits (fun _ => 68) 16

theorem free_cap : 0.64676 < allFree ∧ allFree < 0.64677 := by
  rw [allFree,flat,Caps.power]
  constructor <;> linarith [Price.factors.1,Price.factors.2.1]

theorem cash_cap {v : ℕ → ℝ} (hv : legal v) (m : Mask) (j : Bool) (t z : ℕ → ℝ) :
    funds v m j t z ≤ allFree :=
  credits_le (fun i _ => (local_account hv m j t z i).2)

def one (_ : ℕ) : ℝ := 0.5

theorem price_one (i : ℕ) : tariff one i = 1 := by norm_num [tariff,cost,one]
theorem half_legal : legal one := by intro i;norm_num [one,cost]
theorem kicks_iff (z : ℕ → ℝ) : kicks one z ↔ errors 500 z := by
  unfold kicks errors
  norm_num [one,pp,rate,S]

def budget (m : Mask) :=
  credits (fun i => if moves m i then 64 else 68) 16

theorem wallet (m : Mask) (j : Bool) {t z : ℕ → ℝ}
    (ht : Travel.permitted t) (hz : errors 500 z) :
    funds one m j t z = budget m := by
  have eq (i : ℕ) (hi : i < 16) :
      savedUnits one m j t z i = if moves m i then 64 else 68 := by
    unfold savedUnits
    simp only [new_motion m j ht hz (show i < 17 by omega),price_one,
      show (65:ℝ)-1=64 by norm_num]
  exact le_antisymm (credits_le (fun i hi => (eq i hi).le))
    (credits_le (fun i hi => (eq i hi).ge))

theorem floor_budget (m : Mask) : 0.625 < budget m := by
  rcases m with ⟨x,y⟩
  cases x <;> cases y <;>
    norm_num [budget,credits,moves,off,mode,Travel.plan,Drain.speed,Cross.splitRate,
      rate,S,unitPrice,mc2,Rhythm.lo]

/-- One fixed orientation and threshold across both possible histories. -/
def decision (flip : Bool) (E k x y : ℝ) :=
  if flip then Meter.Meets noise E y x k else Meter.Meets noise E x y k

def runs (v : ℕ → ℝ) (m : Mask) (j : Bool) (t z : ℕ → ℝ) :=
  Travel.permitted t ∧ kicks v z ∧ honest m j t z

def canRead (m : Mask) :=
  ∃ (v : ℕ → ℝ) (E k : ℝ) (flip : Bool), legal v ∧ 0 ≤ E ∧
    (∀ j t z, runs v m j t z → E ≤ funds v m j t z) ∧
    ∀ t z t' z', runs v m false t z → runs v m true t' z' →
      decision flip E k (endLevel m false t z) (endLevel m true t' z')

theorem includes_center {v : ℕ → ℝ} (hv : legal v) (m : Mask) (j : Bool) :
    runs v m j center still := by
  refine ⟨centered,fun i => ?_,conserved_run m j centered calm⟩
  rw [still,abs_zero]
  exact mul_nonneg Ten.pp_pos.le (hv i).1.le

theorem baseline : canRead normal := by
  refine ⟨one,0.625,0.41762375,true,half_legal,by norm_num,?_,?_⟩
  · rintro j t z ⟨ht,hz,_⟩
    rw [wallet normal j ht ((kicks_iff z).mp hz)]
    exact (floor_budget _).le
  · rintro t z t' z' ⟨ht,hz,_⟩ ⟨ht',hz',_⟩
    obtain ⟨a,aa⟩ := (path normal false ht ((kicks_iff z).mp hz)).2
    obtain ⟨b,bb⟩ := (path normal true ht' ((kicks_iff z').mp hz')).2
    norm_num [S,band,normal] at a bb
    have l : endLevel normal true t' z' ≤ 0.4174343 := by unfold normal;linarith only [bb]
    have r : 0.4178132 ≤ endLevel normal false t z := by unfold normal;linarith only [a]
    change Meter.Meets noise 0.625 (endLevel normal true t' z') (endLevel normal false t z) 0.41762375
    exact Edges.widen (by norm_num) (by norm_num [Meter.Meets,noise,kB]) l r

end Payout
