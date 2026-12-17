import CleanPeaches.Translation.Precision
import APCILeanAudit.Interface

/-! Optional client of the unchanged APCI interface.
The event carries the actual state and the delivered reading. -/
namespace PrecisionBridge

open APCILeanAudit CleanPeaches.Precision

variable {X Y Z : Type*} (allows : X → Y → Prop) (ask : X → Z)

theorem instrument :
    ExactOnReachable (shown (allows := allows)) (answer ask) ↔ readable allows ask := by
  rw [exactOnReachable_iff_fiberConstant,readable,CleanPeaches.CorpusReceipt.decodes_iff]
  exact ⟨fun h x y same _ ↦ h same,fun h _ _ same ↦ h _ _ same rfl⟩

theorem closed_interval (f : X → ℝ) (ε : ℝ) :
    ExactOnReachable (shown (allows := within f ε)) (answer ask) ↔
      ∀ x u, ask x ≠ ask u → 2*ε < |f x - f u| := by
  rw [instrument,separation]

theorem no_repair {W : Type*} (post : Y → W) {x u : X} {y : Y}
    (a : allows x y) (b : allows u y) (diff : ask x ≠ ask u) :
    ¬ ExactOnReachable (post ∘ shown (allows := allows)) (answer ask) := by
  let left : Event allows := ⟨(x,y),a⟩
  let right : Event allows := ⟨(u,y),b⟩
  have same : shown left = shown right := rfl
  exact fun h ↦ diff (exactOnReachable_implies_fiberConstant h
    (collision_persists_under_postprocessing post same))

end PrecisionBridge
