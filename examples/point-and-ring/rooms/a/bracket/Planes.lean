import Balance

/-! Lower support planes for the normalized probe cost 4/x².
The slack of a near-optimal array bounds the error of each sensor. -/
noncomputable section
namespace RingLab.Probe.Band

def cutLow : ℝ := 0.061
def cutHigh : ℝ := 0.069
def sideLow : ℝ := 0.130
def room : ℝ := 1.6

theorem tangent {x t : ℝ} (hx : 0<x) (ht : 0<t) :
    charge t + 8/t^3*(t-x) ≤ charge x := by
  have id : charge x - (charge t + 8/t^3*(t-x)) =
      4*(t-x)^2*(t+2*x)/(t^3*x^2) := by
    unfold charge;field_simp;ring
  apply sub_nonneg.mp
  rw [id]
  positivity

structure Weight where
  l : ℝ
  k : ℝ

def Valid (w : Weight) :=
  0<w.l ∧ w.k^3 ≤ 27*w.l^2

def Floor (t : ℝ) (w : Weight) :=
  0<t ∧ w.l≤8/t^3 ∧ w.k+room ≤ 4/t^2+w.l*t

def Ceiling (t : ℝ) (w : Weight) :=
  0<t ∧ 8/t^3≤w.l ∧ w.k+room ≤ 4/t^2+w.l*t

def Well (w : Weight) := Valid w ∧ Floor cutLow w ∧ Ceiling cutHigh w

theorem plane {x : ℝ} (hx : 0<x) {w : Weight} (h : Valid w) :
    w.k ≤ charge x + w.l*x := by
  let u := charge x
  let v := w.l*x/2
  have hp := h.1
  have id : (u+2*v)^3-27*w.l^2=(u-v)^2*(u+8*v) := by
    have hv : u*v^2=w.l^2 := by unfold u v charge;field_simp;ring
    rw [←hv];ring
  have hu : 0<u := by unfold u charge;positivity
  have hv : 0<v := by unfold v;positivity
  have cube : w.k^3 ≤ (u+2*v)^3 := h.2.trans (by apply sub_nonneg.mp;rw [id];positivity)
  rw [show 2*v=w.l*x by unfold v;ring] at cube
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp cube

theorem floor_bound {x t : ℝ} {w : Weight} (a : Floor t w) (hx : 0<x)
    (small : charge x + w.l*x-w.k < room) : t<x := by
  by_contra! le
  have edge : w.k+room ≤ charge t+w.l*t := a.2.2
  linarith [tangent hx a.1,mul_le_mul_of_nonneg_right a.2.1 (sub_nonneg.mpr le)]

theorem ceiling_bound {x t : ℝ} {w : Weight} (a : Ceiling t w) (hx : 0<x)
    (small : charge x + w.l*x-w.k < room) : x<t := by
  by_contra! le
  have edge : w.k+room ≤ charge t+w.l*t := a.2.2
  linarith [tangent hx a.1,mul_le_mul_of_nonneg_right a.2.1 (sub_nonneg.mpr le)]

theorem limits {x : ℝ} {w : Weight} (a : Well w) (hx : 0<x)
    (small : charge x + w.l*x-w.k < room) : cutLow<x ∧ x<cutHigh :=
  ⟨floor_bound a.2.1 hx small,ceiling_bound a.2.2 hx small⟩

/-- b prices the tighter comparison, c the looser one. Shared
centre probes pay the sum of both multipliers exactly once. -/
structure Rate where
  b : Weight
  c : Weight
  both : ℝ

def Rate.shared (r : Rate) : Weight := ⟨r.b.l+r.c.l,r.both⟩
def Rate.more (r : Rate) := r.both-r.b.k
def Good (r : Rate) :=
  Well r.b ∧ Valid r.c ∧ Floor sideLow r.c ∧ Well r.shared ∧
    r.more+room ≤ r.c.k ∧ 10000<r.b.l

def ceilingB : ℝ := 0.197107858
def ceilingC : ℝ := 0.272504293
def Rate.marginalB (r : Rate) := 2*r.b.k-r.b.l*ceilingB
def Rate.marginalC (r : Rate) := r.c.k+r.more-r.c.l*ceilingC
def Rate.base (r : Rate) (m n : ℕ) :=
  2*(r.b.l+r.c.l) + m*r.marginalB + n*r.marginalC

#print axioms tangent
#print axioms plane
#print axioms limits
end RingLab.Probe.Band
