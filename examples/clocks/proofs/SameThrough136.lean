import PairDelayProof
import CollatzMarks.MinusFive.Powers

namespace SameThrough136
open CollatzMarks Beyond CleanPeaches.Layer
/-- A complete record of yes/no answers through 136 can agree while
the very next question separates the paths. -/
theorem at137 :
    (∀ i≤136, Clear 4317967655710512465309231 0 i ∧ Clear (2^81-5) 0 i) ∧
    ¬Clear 4317967655710512465309231 0 137 ∧ Clear (2^81-5) 0 137 := by
  have hit := PairDelayProof.at137.1
  have miss := MinusFive.through_137
  exact ⟨fun i le => ⟨(hit i).mpr (by omega),miss.earlier (by omega)⟩,
    (hit _).not.mpr (lt_irrefl _),miss⟩

def history (n : ℕ) : ℕ → Prop := fun i => i≤136 ∧ ¬Clear n 0 i

theorem undecided :
    OpenAt history (fun _ => ()) (fun n => ¬Clear n 0 137) 4317967655710512465309231 := by
  have records : history (2^81-5)=history 4317967655710512465309231 := by
    funext i
    apply propext
    exact ⟨fun h => (h.2 (at137.1 _ h.1).2).elim,fun h => (h.2 (at137.1 _ h.1).1).elim⟩
  exact ⟨fun yes => yes _ records rfl at137.2.2,fun no => no _ rfl rfl at137.2.1⟩

end SameThrough136
