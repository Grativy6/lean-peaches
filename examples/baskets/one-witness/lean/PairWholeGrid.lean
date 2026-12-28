import PairLedger
import PairVertex
namespace PairWholeGrid
open PairStrips PairLedger PairVertex



def Digit (k : Int) := k=1 ∨ k=10 ∨ k=100 ∨ k=1000 ∨ k=10000 ∨ k=100000 ∨ k=1000000

theorem place_law (n : Nat) (bound : n ≤ 6) : Digit ((10:Int)^n) := by
  by_cases h0 : n=0
  · subst n;unfold Digit;decide
  by_cases h1 : n=1
  · subst n;unfold Digit;decide
  by_cases h2 : n=2
  · subst n;unfold Digit;decide
  by_cases h3 : n=3
  · subst n;unfold Digit;decide
  by_cases h4 : n=4
  · subst n;unfold Digit;decide
  by_cases h5 : n=5
  · subst n;unfold Digit;decide
  have e : n=6 := by omega
  subst n;unfold Digit;decide

theorem aligned_law (k u v : Int) (digit : Digit k) (row : rows k v)
    (scope : onGrid k u v) : aligned k u v := by
  unfold rows at row
  change -86620651*k - 1500000 ≤ 1000000*v ∧ 1000000*v ≤ -86168726*k+500000 at row
  rcases digit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range0 pass0_law
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range1 pass1_law
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range2 pass2_law
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range3 pass3_law
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range4 pass4_law
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range5 pass5_law
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range6 pass6_law
end PairWholeGrid
