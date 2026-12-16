import Catalogue
import Ordered

namespace PrimeWorkshop.Frontier
open Mask

/-- Every Pascal row from 2 through 819 admits a single increasing
chain of minimum rosters, including every budget beyond the last change. -/
theorem before820 {k : ℕ} (lo : 2 ≤ k) (hi : k < 820) : chain k := by
  have small : k ≤ 820 := hi.le
  by_cases lt2 : k < 34
  · exact group verified2 (by omega) (by change k < 34; exact lt2) small
  by_cases lt34 : k < 66
  · exact group verified34 (by omega) (by change k < 66; exact lt34) small
  by_cases lt66 : k < 98
  · exact group verified66 (by omega) (by change k < 98; exact lt66) small
  by_cases lt98 : k < 130
  · exact group verified98 (by omega) (by change k < 130; exact lt98) small
  by_cases lt130 : k < 162
  · exact group verified130 (by omega) (by change k < 162; exact lt130) small
  by_cases lt162 : k < 194
  · exact group verified162 (by omega) (by change k < 194; exact lt162) small
  by_cases lt194 : k < 226
  · exact group verified194 (by omega) (by change k < 226; exact lt194) small
  by_cases lt226 : k < 258
  · exact group verified226 (by omega) (by change k < 258; exact lt226) small
  by_cases lt258 : k < 290
  · exact group verified258 (by omega) (by change k < 290; exact lt258) small
  by_cases lt290 : k < 322
  · exact group verified290 (by omega) (by change k < 322; exact lt290) small
  by_cases lt322 : k < 354
  · exact group verified322 (by omega) (by change k < 354; exact lt322) small
  by_cases lt354 : k < 386
  · exact group verified354 (by omega) (by change k < 386; exact lt354) small
  by_cases lt386 : k < 418
  · exact group verified386 (by omega) (by change k < 418; exact lt386) small
  by_cases lt418 : k < 450
  · exact group verified418 (by omega) (by change k < 450; exact lt418) small
  by_cases lt450 : k < 482
  · exact group verified450 (by omega) (by change k < 482; exact lt450) small
  by_cases lt482 : k < 514
  · exact group verified482 (by omega) (by change k < 514; exact lt482) small
  by_cases lt514 : k < 546
  · exact group verified514 (by omega) (by change k < 546; exact lt514) small
  by_cases lt546 : k < 578
  · exact group verified546 (by omega) (by change k < 578; exact lt546) small
  by_cases lt578 : k < 610
  · exact group verified578 (by omega) (by change k < 610; exact lt578) small
  by_cases lt610 : k < 642
  · exact group verified610 (by omega) (by change k < 642; exact lt610) small
  by_cases lt642 : k < 674
  · exact group verified642 (by omega) (by change k < 674; exact lt642) small
  by_cases lt674 : k < 706
  · exact group verified674 (by omega) (by change k < 706; exact lt674) small
  by_cases lt706 : k < 738
  · exact group verified706 (by omega) (by change k < 738; exact lt706) small
  by_cases lt738 : k < 770
  · exact group verified738 (by omega) (by change k < 770; exact lt738) small
  by_cases lt770 : k < 802
  · exact group verified770 (by omega) (by change k < 802; exact lt770) small
  by_cases lt802 : k < 820
  · exact group verified802 (by omega) (by change k < 820; exact lt802) small
  omega

end PrimeWorkshop.Frontier
