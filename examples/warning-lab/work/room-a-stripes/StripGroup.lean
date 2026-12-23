import WideSpacing
import NarrowInput
import DistinctAddress

noncomputable section
namespace Stripes.Stride
open Finset Slide Phase Density Window.Settling

variable {b m L w R J H e z n g v t a y : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}

theorem near_order (h : Limits b m L w R J H e z n g v) : L ≤ e+z+w := by
  have := h.width
  have := h.depth
  omega

/-- The precision estimates still apply after centring on an
    arbitrarily late short interval within the larger range. -/
theorem group_limit (h : Limits b m L w R J H e z n g v)
    (small : ∀ t ∈ s, t ≤ 2^L) (narrow : Narrow s w)
    (data : ∀ t ∈ s, Reading b m R J H (f t) t)
    (group : ∀ t ∈ s, ∀ i ∈ s, Mass.key b (f t)=Mass.key b (f i)) : s.card < n := by
  have budget := Stride.allowance h
  have cut := steps h
  by_cases two : 1 < s.card
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0<s.card by omega)
    have clear (x : ℕ) (hx : x ∈ s) := under h (data _ hx)
    have original (x : ℕ) (hx : x ∈ s) :=
      old_root budget.start (data _ hx) (clear _ hx) cut.takes cut.costs
    have pos := Mass.positive (original i hi) (by have := cut.classes;omega)
    have close (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) :=
      approach pos (original x hx) (original y hy) (group x hx y hy) cut.brings
    have one (x : ℕ) (hx : x ∈ s) :=
      tangent budget.start (data _ hx) (clear _ hx) (clear i hi) (close x hx i hi)
        (Nat.sub_le _ _) cut.first cut.second
    obtain ⟨v0,vt,ord⟩ := derivative_cap pos
      (old_of_le (original i hi) (by have := cut.brings;omega))
    let D : ℚ := ((cleared b).eval (f i:ℤ):ℤ) -
      (((cleared b).derivative.eval (f i:ℤ):ℤ):ℚ)*(f i:ℚ)
    obtain ⟨A,B,j,price,law⟩ :=
      rational_line (s:=s) (f:=f) (B:=velocity b m (f i) J) (D:=D) (u:=2*m-6*e) ord
        (fun t ht => by convert one t ht using 1;unfold D;ring)
    have high : ∀ t ∈ s, f t ≤ 2^R :=
      fun _ ht => (data _ ht).inside.trans (data _ ht).top.le
    obtain ⟨_,_,_,line⟩ := local_line law small high price (by have := cut.width;omega)
      narrow (near_order h)
      (fun _ hx _ hy => dvd_trans (pow_dvd_pow _ cut.near) (close _ hx _ hy)) two
    exact line_limit budget small data clear line
  have := budget.tests
  omega

end Stripes.Stride
