import CleanPeaches.Translation.Nine
import CleanPeaches.Layer.Strict
import Lean.Util.CollectAxioms

/-! Check the public layer statements and controls against the allowed axiom list. -/
open Lean Elab Command in
run_cmd do
  let claims := [
    ``CleanPeaches.Layer.sound, ``CleanPeaches.Layer.readable,
    ``CleanPeaches.Layer.do_not_claim_more_than_the_layer_permits,
    ``CleanPeaches.Layer.greatest, ``CleanPeaches.Layer.exact_iff,
    ``CleanPeaches.Layer.forget, ``CleanPeaches.Layer.that_does_not_follow,
    ``CleanPeaches.Layer.FinitePlace.row_only,
    ``CleanPeaches.Layer.FinitePlace.return_test,
    ``CleanPeaches.Layer.FinitePlace.volume_bound,
    ``CleanPeaches.Layer.FinitePlace.volume_eq_iff_return,
    ``CleanPeaches.Layer.FinitePlace.community_supplies_return,
    ``CleanPeaches.Layer.FinitePlace.yes_layer,
    ``CleanPeaches.Layer.FinitePlace.permits_iff,
    ``CleanPeaches.Layer.FinitePlace.witness,
    ``CleanPeaches.Layer.FinitePlace.open_if_missing,
    ``CleanPeaches.Layer.FinitePlace.exact_iff_return,
    ``CleanPeaches.Layer.FinitePlace.volume_eq_iff_permitted,
    ``CleanPeaches.Layer.FinitePlace.volume_eq_iff_decodes,
    ``CleanPeaches.Layer.FinitePlace.at_11880,
    ``CleanPeaches.Layer.FinitePlace.strict_example,
    ``CleanPeaches.Layer.Nine.two_questions, ``CleanPeaches.Layer.Nine.gap,
    ``CleanPeaches.Layer.Nine.repaired, ``CleanPeaches.Layer.signature_is_not_a_grant]
  for claim in claims do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} relies on unexpected {ax}"
    logInfo m!"{claim} | {deps}"
  logInfo m!"{claims.length} declarations passed."
