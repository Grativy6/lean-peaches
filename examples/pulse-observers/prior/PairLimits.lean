import Voices

/- Keep the other eight ceilings at 1 ppb. These are numerical
   certificates, evaluated with rational enclosing inequalities. -/
noncomputable section
namespace PairLimits
open Ten Support Gentle Personal ExamplePrice Drain

def pair (a b : ℝ) (i : ℕ) := if i = 14 then a else if i = 15 then b else 1

def part (a b x : ℝ) := 576*A*x + 24*(speed^2*a+speed*b)
def charge (a b x : ℝ) := unitPrice * (A*cost x + speed^2*cost a + speed*cost b)
def trial (a b x : ℝ) :=
  0.25 ≤ a ∧ a ≤ 1 ∧ 0.25 ≤ b ∧ b ≤ 1 ∧ 0.3 ≤ x ∧ x ≤ 0.45 ∧
  a ≤ 2.8844991406*x ∧ b ≤ 2.8844991406*x

theorem admissible {a b x : ℝ} (ok : trial a b x) :
    floorOK (pair a b) ∧ zone x := by
  obtain ⟨l,u,f,g,p,q,_⟩ := ok
  refine ⟨?_,by constructor <;> linarith [tail_bounds.2]⟩
  intro i _
  unfold pair
  split
  · linarith [tail_bounds.2]
  split <;> linarith [tail_bounds.2]

theorem account {a b x : ℝ} (ok : trial a b x) :
    W (pair a b) x = part a b x + Support.tail ∧
    spend (level (pair a b) x) = charge a b x := by
  obtain ⟨l,u,f,g,p,q,al,bl⟩ := ok
  have y := mul_le_mul_of_nonneg_right scale_box.1 (by linarith : 0 ≤ x)
  have j : ∀ i, level (pair a b) x i =
      if i = 16 then Support.tail else if i=14 then a else if i=15 then b else x := by
    intro i
    unfold level pair
    by_cases m : i=16
    · simp [m]
    by_cases k : i=14
    · subst i
      simp [max_eq_right (by linarith [tail_bounds.2] : Support.tail ≤ a),
        min_eq_left (by linarith : a ≤ scale*x)]
    by_cases n : i=15
    · subst i
      simp [max_eq_right (by linarith [tail_bounds.2] : Support.tail ≤ b),
        min_eq_left (by linarith : b ≤ scale*x)]
    simp [m,k,n,max_eq_right (by linarith [tail_bounds.2] : Support.tail ≤ 1),
      min_eq_right (by linarith : x ≤ 1)]
  norm_num [W,spread,spend,part,charge,tariff,A,early,late,j]
  ring_nf
  simp

def low (a b x : ℝ) := part a b x + 0.0620173672
def high (a b x : ℝ) := part a b x + 0.0620173674
def smaller (a b x : ℝ) :=
  charge a b x + 22415820872.865/(191590.436993-low a b x)^2
def bigger (a b x : ℝ) :=
  charge a b x + 22415820872.867/(191590.436992-high a b x)^2

theorem box {a b x : ℝ} (ok : trial a b x) :
    (low a b x ≤ W (pair a b) x ∧ W (pair a b) x ≤ high a b x) ∧
    smaller a b x ≤ T (pair a b) x ∧ T (pair a b) x ≤ bigger a b x := by
  obtain ⟨w,c⟩ := account ok
  have v := (W_bounds (pair a b) (admissible ok).2).2
  have one : low a b x ≤ W (pair a b) x := by rw [w,low];linarith [tail_bounds.1]
  have two : W (pair a b) x ≤ high a b x := by rw [w,high];linarith [tail_bounds.2]
  have p : 0 < 191590.436992-high a b x := by unfold high; linarith [tail_bounds.1]
  have q := sub_pos.mpr (inside (pair a b) (admissible ok).2)
  have nz := Ten.noise_pos
  obtain ⟨h,k,r,s⟩ := Enclose.precise
  refine ⟨⟨one,two⟩,?_⟩
  unfold smaller bigger T bill
  rw [c]
  constructor <;> gcongr

theorem enough {a b x Y : ℝ} (ok : trial a b x) (f : bigger a b x ≤ 0.63070126610)
    (g : high a b x ≤ Y) : possible (pair a b) Y := by
  obtain ⟨fl,z⟩ := admissible ok
  obtain ⟨⟨_,w⟩,_,t⟩ := box ok
  obtain ⟨v,q,m,e⟩ := realized (pair a b) fl z (t.trans (f.trans base_bounds.1.le))
  exact ⟨v,q,m,fun a b c i j k l => (e a b c i j k l).trans
    (mul_le_mul_of_nonneg_left (w.trans g) pp_pos.le)⟩

theorem short {a b x Y : ℝ} (ok : trial a b x) (f : 0.63070126612 < smaller a b x)
    (g : Y ≤ low a b x) (early : x ≤ 0.36) (u : high a b x ≤ 1500) :
    ¬ possible (pair a b) Y := by
  rintro ⟨v,p,e,c⟩
  obtain ⟨⟨l,r⟩,s,_⟩ := box ok
  have z := (admissible ok).2
  have a1 := steep (tail_pos.trans_le z.1) early
  have a2 := meter_slope (r.trans u)
  have d : 0 ≤ change (pair a b) x := sub_nonneg.mpr (a2.trans a1).le
  have t := sub_nonneg.mpr ((Basket.must_cover p.1 c).trans (g.trans l))
  linarith only [Compare.support p e z,mul_nonneg d t,s,f,base_bounds.2.1]

end PairLimits
