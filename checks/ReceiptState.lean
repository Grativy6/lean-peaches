import CleanPeaches.Translation.ReceiptState

/-! Kernel checks on the concrete texts distributed in examples/. The two completions
below demonstrate why the first answer must include both alternatives. -/

open ReceiptLab
namespace ReceiptLab.Examples

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def openPacket : Packet := receiptPacket% (include_str "../examples/receipts/states/open.json")
def openReply : Reply := receiptReply% (include_str "../examples/receipts/states/open.reply.json")
def forcedPacket : Packet := receiptPacket% (include_str "../examples/receipts/states/forced.json")
def forcedReply : Reply := receiptReply% (include_str "../examples/receipts/states/forced.reply.json")
def commonPacket : Packet := receiptPacket% (include_str "../examples/receipts/states/same-answer.json")
def commonReply : Reply := receiptReply% (include_str "../examples/receipts/states/same-answer.reply.json")
def forcedEdit : EditReply := receiptEdit% (include_str "../examples/receipts/states/forced.edit.json")

theorem open_exact : Exact openPacket openReply "x-even" "ash" := by decide
theorem forced_exact : Exact forcedPacket forcedReply "x-even" "ash" := by decide
theorem common_answer_exact : Exact commonPacket commonReply "x-even" "ash" := by decide
theorem edited_exact : ExactEdit forcedPacket forcedEdit "ash" "subtract-from-y" "4" := by decide

def thirteen : Reading openPacket := ⟨0, by decide⟩
def six : Reading openPacket := ⟨1, by decide⟩
def ash : State openPacket := ⟨0, by decide⟩
def ashAtThirteen : Assignment openPacket := fun i ↦ if i.val = 0 then thirteen else six
def ashAtSix : Assignment openPacket := fun i ↦ if i.val = 1 then thirteen else six
theorem two_sources :
    Completes openPacket ashAtThirteen ∧ Completes openPacket ashAtSix ∧
      atState openPacket ashAtThirteen ash = some ⟨"13", "yes"⟩ ∧
      atState openPacket ashAtSix ash = some ⟨"6", "no"⟩ := by decide

/-- Even a consistent-looking summary fails when a genuine alternative is omitted. -/
def justThirteen : Reply := { openReply with
    possibilities := #[⟨"13", "yes"⟩]
    readingStatus := "forced"
    answerStatus := "resolved"
    reading := .text "13"
    answer := .text "yes" }
theorem missing_alternative : ¬ Exact openPacket justThirteen "x-even" "ash" := by decide
theorem wrong_state : ¬ Exact openPacket openReply "x-even" "birch" := by decide
theorem inference_is_not_disclosure :
    ¬ Exact forcedPacket {forcedReply with inputField := "supplied"} "x-even" "ash" := by decide
theorem wrong_edit : ¬ ExactEdit forcedPacket forcedEdit "ash" "add-to-y" "4" := by decide

-- Only the roster assumption changes. A hidden witness for row 13 frees ash to use row 6.
def moreStates : Packet := { forcedPacket with coverage := .text "open-roster" }
def bothAgain : Reply := { openReply with inputField := "null", assumption := scopeText moreStates }
theorem open_roster_both : Exact moreStates bothAgain "x-even" "ash" := by decide
theorem open_roster_cannot_force :
    ¬ Exact moreStates {forcedReply with assumption := scopeText moreStates} "x-even" "ash" := by decide
theorem partial_decoder_cannot_close :
    ¬ Exact {forcedPacket with coverage := .text "excerpt"} forcedReply "x-even" "ash" := by decide

#print axioms open_exact
#print axioms forced_exact
#print axioms common_answer_exact
#print axioms edited_exact
#print axioms two_sources
#print axioms missing_alternative
#print axioms wrong_state
#print axioms inference_is_not_disclosure
#print axioms wrong_edit
#print axioms open_roster_both
#print axioms visible_iff_extends

end ReceiptLab.Examples
