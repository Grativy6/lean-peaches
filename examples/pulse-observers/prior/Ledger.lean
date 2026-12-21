import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Model inputs, not conclusions about electrons.
   K is Q²/(4π ε₀), H is ℏ c, g = K/H. The shape factor A is 1/2
   for a thin spherical shell. r and R are strictly positive radii. -/
noncomputable section
namespace Ledger

def fieldEnergy (A K r : ℝ) : ℝ := A*K/r
def work (A K r R : ℝ) : ℝ := fieldEnergy A K r - fieldEnergy A K R
def quantum (H R : ℝ) : ℝ := H/R
def units (A g r R : ℝ) : ℝ := A*g*(R-r)/r
def atCut (A g q : ℝ) : ℝ := A*g*(1-q^2)/q^2
def bank (q : ℝ) : ℝ := (1-q^2)/(2*q)

/-- Conversion from dimensional work to terminal-mode energy units. -/
theorem conversion {A K H r R : ℝ} (h : 0 < H) (hr : 0 < r) (hR : 0 < R) :
    work A K r R / quantum H R = units A (K/H) r R := by
  unfold work fieldEnergy quantum units
  field_simp

theorem finite_source {A K r E : ℝ} (hr : 0 < r) (hE : 0 < E) :
    fieldEnergy A K r ≤ E ↔ A*K/E ≤ r := by
  rw [fieldEnergy, div_le_iff₀ hr, div_le_iff₀ hE, mul_comm E r]

theorem release_positive {A K r R : ℝ} (a : 0<A) (k : 0<K) (hr : 0<r) (d : r<R) :
    0 < work A K r R := sub_pos.mpr (div_lt_div_of_pos_left (mul_pos a k) hr d)

theorem two_stages (A K r l R : ℝ) :
    work A K r l + work A K l R = work A K r R := by unfold work;ring

/-- With no external gain, a nonnegative remainder is exactly affordability. -/
theorem affordable {A K H r R n : ℝ} (h : 0<H) (hr : 0<r) (hR : 0<R) :
    (∃ left : ℝ, 0 ≤ left ∧ fieldEnergy A K r =
      fieldEnergy A K R + n*quantum H R + left) ↔ n ≤ units A (K/H) r R := by
  rw [← conversion h hr hR, le_div_iff₀ (show 0 < quantum H R from div_pos h hR)]
  unfold work
  constructor
  · rintro ⟨z,hz,e⟩
    linarith
  · intro enough
    exact ⟨_,sub_nonneg.mpr (show fieldEnergy A K R + n*quantum H R ≤ fieldEnergy A K r by
      linarith),by ring⟩

/-- A shell's first affordable radius with the saved work still available. -/
theorem threshold {g r R n : ℝ} (hg : 0<g) (hr : 0<r) :
    n ≤ units (1/2) g r R ↔ r + 2*n*r/g ≤ R := by
  unfold units
  rw [le_div_iff₀ hr, ← le_sub_iff_add_le', div_le_iff₀ hg]
  constructor <;> intro e <;> linarith

theorem exact_price {g r R n : ℝ} (hg : 0<g) (hr : 0<r) :
    units (1/2) g r R = n ↔ R = r + 2*n*r/g := by
  unfold units
  rw [div_eq_iff hr.ne', ← sub_eq_iff_eq_add', eq_div_iff hg.ne']
  constructor <;> intro e <;> linarith

/-- If the initial radius is g times the middle length, the first
    affordable radius is two middle lengths beyond it, for every g. -/
theorem first_ring {g l R : ℝ} (hg : 0<g) (hl : 0<l) :
    1 ≤ units (1/2) g (g*l) R ↔ g*l + 2*l ≤ R := by
  rw [threshold hg (mul_pos hg hl), show 2*1*(g*l)/g = 2*l by field_simp]

/-- Start with independent shape q and coupling g. -/
theorem scale_free {A g q R : ℝ} (hq : 0<q) (hR : 0<R) :
    units A g (q^2*R) R = atCut A g q := by
  unfold units atCut
  field_simp

theorem adjustable_geometry {g q n : ℝ} (hq : 0<q) (ht : q<1) :
    atCut (1/2) g q = n ↔ g = 2*n*q^2/(1-q^2) := by
  have h : 0 < 1-q^2 := by nlinarith
  rw [atCut, div_eq_iff (by positivity : q^2≠0), eq_div_iff h.ne']
  constructor <;> intro e <;> linarith

theorem shape_scale {q : ℝ} (hq : 0 < q) (A : ℝ) :
    atCut A q q = (2*A) * bank q := by
  unfold atCut bank
  field_simp

theorem linked {q : ℝ} (hq : 0 < q) : atCut (1/2) q q = bank q := by
  rw [shape_scale hq]; ring

theorem bill_positive {q : ℝ} (lo : 0 < q) (hi : q < 1) : 0 < bank q :=
  div_pos (by nlinarith) (by positivity)

/-- Each stage on its own can buy the same fraction of a local unit. -/
theorem separate {q R : ℝ} (lo : 0 < q) (hR : 0 < R) :
    units (1/2) q (q^2*R) (q*R) = (1-q)/2 ∧
    units (1/2) q (q*R) R = (1-q)/2 := by
  unfold units
  constructor <;> field_simp

theorem pooling {q : ℝ} (lo : 0 < q) :
    ((1-q)/2)/q + (1-q)/2 = bank q := by
  unfold bank
  field_simp
  ring

/-- A stored amount keeps its energy. Its buying power changes when
    the reference quantum is evaluated at another radius. -/
theorem reprice {H l R E : ℝ} (h : 0<H) (hl : 0<l) (hr : 0<R) :
    E / quantum H R = (E / quantum H l) * (R/l) := by
  unfold quantum
  field_simp

theorem balance (q : ℝ) : q^2 + (1-q) + q*(1-q) = 1 := by ring

end Ledger
