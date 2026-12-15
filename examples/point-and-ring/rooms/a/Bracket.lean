import Stagger

/-! A bracket for the ring of fastest radii, conditional on one
peak along each ray. No assumptions about a specific angular mode. -/
noncomputable section
namespace RingLab.Probe
open Real

def inner : ℝ := ω 1 8 1
def outer : ℝ := 3 * ω 1 8 9
abbrev topSpeed := onTwo false

theorem separation :
    0<topSpeed ∧ topSpeed/6<topSpeed-inner ∧ topSpeed/6<topSpeed-outer := by
  rw [topSpeed,board_speed]
  have a : exp (3/8)<5/3 := by
    linarith [exp_bound_div_one_sub_of_interval (x:=3/8) (by norm_num) (by norm_num)]
  have b : 9/5<exp (5/8) := by
    linarith [quadratic_le_exp_of_nonneg (x:=5/8) (by norm_num)]
  have i : inner=exp (-(1/2))*exp (3/8)/64 := by
    rw [←exp_add,show -(1/2:ℝ)+3/8= -(1/8) by norm_num]
    norm_num [inner,ω];ring
  have o : outer=3*exp (-(9/8))/64 := by norm_num [outer,ω];ring
  have h := mul_lt_mul_of_pos_left b (exp_pos (-(9/8)))
  rw [←exp_add,show -(9/8:ℝ)+5/8= -(1/2) by norm_num] at h
  rw [i,o]
  exact ⟨by positivity,by linarith [mul_lt_mul_of_pos_left a (exp_pos (-(1/2)))],by linarith⟩

def limit := topSpeed/36
def slopeCap := 4*topSpeed

/-- The maximum radius can vary by angle. These two conditions state
that the speed rises to it on a ray and falls away after it. -/
def SinglePeak (v : ℝ → Circle → ℝ) (ρ : Circle → ℝ) :=
  ∀ z x y, 0≤x → x≤y →
    (y≤ρ z → v x z ≤ v y z) ∧ (ρ z≤x → v y z ≤ v x z)

abbrev Centre := World (@grid 36) (fun _ ↦ limit) slopeCap
abbrev Edge := World (@rim 36) (fun _ ↦ limit) slopeCap

theorem bracket (mid : Centre) (a b : Edge)
    (record : ∀ i, |mid.read i-topSpeed|≤limit)
    (lo : ∀ i, |a.read i-inner|≤limit)
    (hi : ∀ i, |b.read i-outer|≤limit)
    {v : ℝ → Circle → ℝ} {ρ : Circle → ℝ} (shape : SinglePeak v ρ)
    (one : v 1=a.field) (two : v 2=mid.field) (three : v 3=b.field) :
    ∀ z, 1<ρ z ∧ ρ z<3 := by
  obtain ⟨pos,i,o⟩ := separation
  have cap : 0≤slopeCap := by unfold slopeCap;positivity
  have cmp : 4*limit+slopeCap/(2*↑(36:ℕ))=topSpeed/6 := by
    unfold limit slopeCap;push_cast;ring
  have left := separated (by decide) cap mid a record lo (cmp.trans_lt i)
  have right := separated (by decide) cap mid b record hi (cmp.trans_lt o)
  intro z
  constructor
  · by_contra! low
    have bad := (shape z 1 2 (by norm_num) (by norm_num)).2 low
    rw [one,two] at bad
    exact (left z).not_ge bad
  by_contra! high
  have bad := (shape z 2 3 (by norm_num) (by norm_num)).1 high
  rw [two,three] at bad
  exact (right z).not_ge bad

theorem bracket_price (h : ℝ) : 3*36*fee h limit=139968*h^2/topSpeed^2 := by
  have good := separation.1
  unfold limit fee
  field_simp
  ring

#print axioms separation
#print axioms bracket
#print axioms bracket_price
end RingLab.Probe
