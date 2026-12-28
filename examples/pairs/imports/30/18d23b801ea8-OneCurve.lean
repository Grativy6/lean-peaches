import FixedEscape
import CommonCut

noncomputable section
namespace OneCut
open Stripes.Fixed Stripes.Center Finset Polynomial
variable {n σ : ℕ} {live : ℕ → Prop} {w : ℕ → ℕ}

/-- A subset of the large widths on a single normalized conic.
    Same b, i, S, scale and coefficient data at every selected width. -/
def onCurve (n σ : ℕ) (live : ℕ → Prop) : Prop :=
  ∃ (b i S v R : ℕ) (e f g : ℚ), b < i ∧ S ≤ 2^i ∧ Room i σ v R ∧
    Curve e f g v ∧ degreeAt R=n ∧
    ∀ m, live m → Large n σ i m ∧ Nonempty (Point b i S σ e f g m)

def spaced (n σ : ℕ) (w : ℕ → ℕ) :=
  ∀ i j, i<j → j≤n → 2*w i+σ < w j

/-- All persistent orders on this source must fit one cut.
    This bounds how many different orders can occur without computing
    the last width. -/
theorem order_cap {b i S v R : ℕ} {e f g : ℚ}
    (left : b < i) (side : S ≤ 2^i) (ok : Room i σ v R)
    (curve : Curve e f g v) (rank : degreeAt R=n)
    (T : Finset ℕ)
    (shape : ∀ h ∈ T, ∃ m : ℕ, Large n σ i m ∧ ∃ t : Point b i S σ e f g m, t.l=h) :
    T.card ≤ n := by
  subst n
  let P := test (model b S i σ e f g (degreeAt R)) i σ (degreeAt R)
  have tail (h : ℕ) (hh : h ∈ T) :
      ∃ N, ∀ k ≥ N, reads (P k) (degreeAt R) h := by
    obtain ⟨m,room,t,rfl⟩ := shape h hh
    exact ⟨initialCut (degreeAt R) m,fun k hi => t.all_reads curve room k hi⟩
  obtain ⟨U,all⟩ := finite_max tail
  let k := max U (chosen i R)
  by_contra! many
  exact leading ok curve left side (le_max_right _ _) (top_integral
    (test_degree _ _ _ _ _) many (all k (le_max_left _ _)))

theorem spaced_out (env : onCurve n σ live) (far : spaced n σ w) :
    ¬∀ j ≤ n, live (w j) := by
  classical
  intro fail
  obtain ⟨b,i,S,v,R,e,f,g,left,side,ok,curve,rank,all⟩ := env
  have points (j : ℕ) (hj : j≤n) : ∃ h : ℕ,
      (w j ≤ h+σ ∧ h ≤ 2*w j) ∧
      Large n σ i (w j) ∧ ∃ t : Point b i S σ e f g (w j), t.l=h := by
    obtain ⟨room,⟨t⟩⟩ := all _ (fail _ hj)
    exact ⟨t.l,⟨t.low,t.high⟩,room,t,rfl⟩
  choose! c cover using points
  have distinct : Set.InjOn c ↑(range (n+1)) := by
    intro x hx y hy eq
    have lx := mem_range_succ_iff.mp hx
    have ly := mem_range_succ_iff.mp hy
    have tx := (cover x lx).1
    have ty := (cover y ly).1
    rcases lt_trichotomy x y with lo|same|hi
    · have := far x y lo ly;omega
    · exact same
    · have := far y x hi lx;omega
  have lim := order_cap left side ok curve rank ((range (n+1)).image c) (by
    intro h hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact ⟨w j,(cover j (mem_range_succ_iff.mp hj)).2⟩)
  rw [card_image_iff.mpr distinct,card_range] at lim
  omega

end OneCut
