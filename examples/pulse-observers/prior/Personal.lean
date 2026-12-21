import HalfCap

/- The input is an arbitrary vector of upper bounds in ppb.
   Only entries corresponding to actual closings carry obligations.
   In Lean, pulse i+1 has index i. -/
noncomputable section
namespace Personal
open Ten Support Basket Gentle ExamplePrice Drain

def live (i : ℕ) := i < 17 ∧ Travel.stroke i = true
def honors (v h : ℕ → ℝ) := ∀ i, live i → v i ≤ h i
def floorOK (h : ℕ → ℝ) := ∀ i, live i → Support.tail ≤ h i
def possible (h : ℕ → ℝ) (W : ℝ) := ∃ v, reads v ∧ honors v h ∧ covers v W
def optimal (h : ℕ → ℝ) (W : ℝ) :=
  possible h W ∧ ∀ y, possible h y → W ≤ y

theorem floor_needed {v h : ℕ → ℝ} (p : reads v) (q : honors v h) : floorOK h :=
  fun i hi => ((minimum (p.1 i).1 (p.1 i).2).trans (min_le_left _ _)).trans (q i hi)

theorem zero_blocks {h : ℕ → ℝ} {i : ℕ} (on : live i) (no : h i = 0)
    (W : ℝ) : ¬ possible h W := by
  rintro ⟨v,r,e,_⟩
  exact tail_pos.not_ge ((floor_needed r e i on).trans no.le)

theorem relaxation {h k : ℕ → ℝ} {W : ℝ} (ok : possible h W)
    (r : ∀ i, live i → h i ≤ k i) : possible k W := by
  obtain ⟨v,a,b,c⟩ := ok
  exact ⟨v,a,fun i hi => (b i hi).trans (r i hi),c⟩

def scale := Classical.choose Enclose.cube

theorem scale_box : 2.8844991406 ≤ scale ∧ scale ≤ 2.8844991407 :=
  (Classical.choose_spec Enclose.cube).1
theorem scale_cube : scale^3 = 24 := (Classical.choose_spec Enclose.cube).2
theorem scale_pos : 0 < scale := by linarith [scale_box.1]

def zone (x : ℝ) := Support.tail ≤ x ∧ x ≤ 0.6
def level (h : ℕ → ℝ) (x : ℝ) (i : ℕ) :=
  if i = 16 then Support.tail
  else min (max Support.tail (h i)) (if i = 14 ∨ i = 15 then scale*x else x)

def W (h : ℕ → ℝ) (x : ℝ) := spread (level h x)
def T (h : ℕ → ℝ) (x : ℝ) := spend (level h x) + bill (W h x)
def meterRate (w : ℝ) := 4*J*Support.slope (halfGap-w)
def change (h : ℕ → ℝ) (x : ℝ) := Support.rate x - meterRate (W h x)

variable (h : ℕ → ℝ)
theorem left_zone : zone Support.tail := ⟨le_rfl,by linarith [tail_bounds.2]⟩
theorem right_zone : zone 0.6 := ⟨by linarith [tail_bounds.2],le_rfl⟩

theorem level_range {x : ℝ} (z : zone x) (i : ℕ) :
    Support.tail ≤ level h x i ∧ level h x i ≤ 2 := by
  have l := mul_le_mul (by linarith [scale_box.1] : (1:ℝ) ≤ scale) z.1 tail_pos.le scale_pos.le
  have u := mul_le_mul scale_box.2 z.2 (tail_pos.le.trans z.1) (by norm_num)
  unfold level
  split
  · exact ⟨le_rfl,by linarith [tail_bounds.2]⟩
  · split <;> refine ⟨le_min (le_max_left _ _) ?_,(min_le_right _ _).trans ?_⟩ <;>
      linarith [z.1,z.2]

theorem valid {x : ℝ} (z : zone x) : legal (level h x) := by
  intro i
  have l := (level_range h z i).1
  refine ⟨tail_pos.trans_le l,?_⟩
  rcases l.eq_or_lt with e|e
  · rw [← e,last_paid]
  · exact (smaller tail_pos e).le.trans last_paid.le

theorem guarded {x : ℝ} (z : zone x) : narrow (level h x) :=
  fun i => (level_range h z i).2.trans (by norm_num)

theorem respects (p : floorOK h) (x : ℝ) : honors (level h x) h := by
  intro i hi
  unfold level
  split
  · exact p i hi
  · exact (min_le_left _ _).trans (max_le (p i hi) le_rfl)

theorem W_bounds {x : ℝ} (z : zone x) : 0 ≤ W h x ∧ W h x ≤ 8200 := by
  have p := Ten.speed_pos
  have l (i : ℕ) := (valid h z i).1
  have u (i : ℕ) := (level_range h z i).2
  have comp : W h x ≤ wave 2 2 := by
    have ee : early (level h x) ≤ early (fun _ => 2) := by unfold early;gcongr <;> apply u
    have ll : late (level h x) ≤ late (fun _ => 2) := by unfold late;gcongr <;> apply u
    have last : level h x 16 = Support.tail := by simp [level]
    unfold W spread wave A D
    rw [last]
    unfold early at ee ⊢
    unfold late at ll ⊢
    linarith only [ee,ll]
  have upper : wave 2 2 ≤ 8200 := by
    unfold wave
    linarith [weights.2.1,weights.2.2.2.1,tail_bounds.2]
  refine ⟨?_,comp.trans upper⟩
  have a := l 1
  have b := l 3
  have c := l 5
  have d := l 7
  have e := l 9
  have f := l 11
  have g := l 13
  have j := l 14
  have k := l 15
  have m := l 16
  unfold W spread early late
  positivity

theorem inside {x : ℝ} (z : zone x) : W h x < halfGap :=
  (W_bounds h z).2.trans_lt (by linarith [heat_bounds.1])

theorem funded {x : ℝ} (z : zone x) (aff : T h x ≤ B 3) : reads (level h x) :=
  sufficient (valid h z) (guarded h z) (inside h z) aff

theorem realized (p : floorOK h) {x : ℝ} (z : zone x) (aff : T h x ≤ B 3) :
    possible h (W h x) :=
  ⟨level h x,funded h z aff,respects h p x,covers_all (guarded h z)⟩

end Personal
