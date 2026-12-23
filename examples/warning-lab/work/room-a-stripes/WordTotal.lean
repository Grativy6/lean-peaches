import WordTree
import TreeCount

namespace Stripes.Moments
open Window.Roots

theorem short_upper : (places 26496745749838).card+2 ≤ 26496745749838 := by
  apply places_of_gap
  apply le_trans _ (along _ 138 8 (by decide))
  exact lost_at (class_split class_334 (by decide))

theorem short_lower : 26496745749836 ≤ (places 26496745749838).card := by
  have low := Tree.certificate_lower Tree.Word.part0d0_ok
  rw [Tree.Word.totals] at low
  dsimp only at low
  omega

/-- The shorter input selected by the first nine levels has exactly
    two missing roots. The tree verifying this total is separate from
    the agreement of the nine levels. -/
theorem short_exact : (places 26496745749838).card = 26496745749836 := by
  have := short_upper
  have := short_lower
  omega

end Stripes.Moments
