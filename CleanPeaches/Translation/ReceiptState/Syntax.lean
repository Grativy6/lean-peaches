module

public import CleanPeaches.Translation.ReceiptState.Edit
public meta import CleanPeaches.Translation.ReceiptState.Edit
public meta import CleanPeaches.Translation.ReceiptState.Packet
public meta import Lean.Elab.Term

public meta section

open Lean
namespace ReceiptLab

/-- The Lean JSON parser reads the supplied UTF-8 text at elaboration time. The resulting
literal packet and reply are the explicit data in the kernel-checked proposition. -/
def quoteJson (T : Type) [FromJson T] [ToExpr T] (t : Syntax) : Elab.Term.TermElabM Expr := do
  let e ← Elab.Term.elabTermEnsuringType t (mkConst ``String)
  let .lit (.strVal source) ← Meta.whnf e | throwError "Expected JSON text or include_str"
  let .ok j := Json.parse source | throwError "Invalid JSON text"
  match (fromJson? j : Except String T) with
  | .ok value => return toExpr value
  | .error why => throwError "Invalid receipt field: {why}"

elab "receiptPacket% " t:term : term => quoteJson Packet t
elab "receiptReply% " t:term : term => quoteJson Reply t

elab "receiptEdit% " t:term : term => quoteJson EditReply t

end ReceiptLab
