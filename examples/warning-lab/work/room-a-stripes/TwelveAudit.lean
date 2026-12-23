import TwelveTree
import TreeCount
import ThirteenEmpty

namespace Stripes.Density
open Window.Roots
open scoped Classical

theorem full_4095 : (places 4095).card = 4095 := by
  have low := Tree.certificate_lower Tree.Twelve.part0d0_ok
  rw [Tree.Twelve.totals] at low
  dsimp only at low
  have high : (places 4095).card ≤ 4095 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (binary_degree 4095).le)
  omega

theorem empty_but_full :
    12 < (weakSet 4095 12).card ∧ (places 4095).card = 4095 :=
  ⟨thirteen,full_4095⟩

end Stripes.Density

#print axioms Stripes.Tree.Twelve.part0d0_ok
#print axioms Stripes.Tree.Twelve.totals
#print axioms Stripes.Density.full_4095
#print axioms Stripes.Density.empty_but_full
