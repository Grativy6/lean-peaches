import Reflow

/- Two certificate families. The first encloses all allowed runs with
   onset uncertainty 1 ppb and ripple 0.5 ppb. The second isolates the
   nominal trajectories more tightly for the price obstruction. -/
noncomputable section
namespace Tracks
open Skip Reflow Tubes Leaky Travel Bucket

def band (m : Mask) (large : Bool) : Box :=
  match m.no15,m.no16,large with
  | false,false,false => ⟨417813200000,417847300000⟩
  | false,false,true  => ⟨417400200000,417434300000⟩
  | true,false,false  => ⟨329067500000,329069100000⟩
  | true,false,true   => ⟨329083700000,329085300000⟩
  | false,true,false  => ⟨1023665600000,1023667100000⟩
  | false,true,true   => ⟨1023682800000,1023684300000⟩
  | true,true,false   => ⟨1027364700000,1027364770000⟩
  | true,true,true    => ⟨1027364030000,1027364100000⟩

def exactBox (m : Mask) (large : Bool) : Box :=
  match m.no15,m.no16,large with
  | false,false,false => ⟨417830200000,417830280000⟩
  | false,false,true  => ⟨417417220000,417417300000⟩
  | true,false,false  => ⟨329068307000,329068311000⟩
  | true,false,true   => ⟨329084482000,329084486000⟩
  | false,true,false  => ⟨1023666321000,1023666325000⟩
  | false,true,true   => ⟨1023683529000,1023683533000⟩
  | true,true,false   => ⟨1027364737000,1027364737200⟩
  | true,true,true    => ⟨1027364063000,1027364063300⟩

def part (bigger : Bool) : ℕ := if bigger then B else A
def source (bigger : Bool) : ℝ := if bigger then b else a

theorem full_check (m : Mask) (j : Bool) :
    check m 1000 500 (part j) (band m j) 17 0 Cross.point = true := by
  rcases m with ⟨u,v⟩
  cases u <;> cases v <;> cases j <;> decide +kernel

theorem quiet_check (m : Mask) (j : Bool) :
    check m 0 0 (part j) (exactBox m j) 17 0 Cross.point = true := by
  rcases m with ⟨u,v⟩
  cases u <;> cases v <;> cases j <;> decide +kernel

theorem prices (j : Bool) :
    (part j:ℝ) ≤ S*source j ∧ S*source j ≤ (part j:ℝ)+1 := by
  cases j
  · exact price_a
  · exact price_b

def endLevel (m : Mask) (j : Bool) (t z : ℕ → ℝ) := Skip.level m (source j) t z 17
def honest (m : Mask) (j : Bool) (t z : ℕ → ℝ) :=
  ∀ i, i < 17 → 0 ≤ drain m i (t i) (z i) (rawLevel m (source j) t z i) ∧
    0 ≤ Skip.level m (source j) t z (i+1)

theorem path (m : Mask) (j : Bool) {t z : ℕ → ℝ} (ht : permitted t)
    (hz : errors 500 z) :
    (∀ i, i < 17 → validStep m (source j) t z i) ∧
    holds (band m j) (endLevel m j t z) := by
  have start : holds Cross.point (Skip.level m (source j) t z 0) := by
    simp [Cross.point,Skip.level,holds]
  obtain ⟨good,done⟩ := Reflow.sound le_rfl le_rfl ht hz (prices j) (full_check m j) start
  exact ⟨fun i hi => good i (Nat.zero_le i) hi,done⟩

theorem conserved_run (m : Mask) (j : Bool) {t z : ℕ → ℝ} (ht : permitted t)
    (hz : errors 500 z) : honest m j t z := by
  intro i hi
  obtain ⟨⟨_,_,u⟩,v⟩ := (path m j ht hz).1 i hi
  exact ⟨u,v⟩

theorem new_motion (m : Mask) (j : Bool) {t z : ℕ → ℝ} (ht : permitted t)
    (hz : errors 500 z) {i : ℕ} (hi : i < 17) :
    released m i (t i) (rawLevel m (source j) t z i) ↔ moves m i = true :=
  ((path m j ht hz).1 i hi).1.2.1

theorem last (m : Mask) (j : Bool) {t z : ℕ → ℝ} (ht : permitted t)
    (hz : errors 500 z) :
    let x := rawLevel m (source j) t z 16
    if m.no16 then release 25 (t 16) x = 1
    else 0 < release 25 (t 16) x ∧ release 25 (t 16) x < 1 := by
  have p := ((path m j ht hz).1 16 (by decide)).1.1 (end_modes m).2.2.2
  rw [(end_modes m).2.2.1] at p
  let x := rawLevel m (source j) t z 16
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left h] at p
    have h₁ : t 16+0.04 ≤ x := p
    change release 25 (t 16) x = 1
    exact min_eq_left (by linarith [le_max_right (0:ℝ) (x-t 16)])
  · rename_i h
    rw [ite_eq_right h] at p
    have h₁ : t 16 < x ∧ x < t 16+0.04 := p
    change 0 < release 25 (t 16) x ∧ release 25 (t 16) x < 1
    rw [release,max_eq_right (sub_pos.mpr h₁.1).le,min_eq_right (by linarith [h₁.2])]
    constructor <;> linarith [h₁.1,h₁.2]

def center (_ : ℕ) : ℝ := 1
def still (_ : ℕ) : ℝ := 0
def quiet (m : Mask) (j : Bool) := endLevel m j center still

theorem centered : permitted center := Back.no_wobble 1000
theorem calm : errors 500 still := by intro i;norm_num [still,rate,S]

theorem nominal_end (m : Mask) (j : Bool) :
    holds (exactBox m j) (quiet m j) := by
  have start : holds Cross.point (Skip.level m (source j) center still 0) := by
    simp [Cross.point,Skip.level,holds]
  have a : nominal 0 center := Back.no_wobble 0
  have b : errors 0 still := by intro i;norm_num [still,rate]
  exact (Reflow.sound (by decide) (by decide) a b (prices j) (quiet_check m j) start).2

end Tracks
