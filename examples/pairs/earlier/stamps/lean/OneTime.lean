import ClockOrder
namespace Stamp
open EveryTimestamp

-- The whole log occupies a single clock bucket.
def oneTime (n : Nat) : Clock n := ⟨fun _ => 0,fun _ _ _ _ => Nat.le_refl _⟩
def allEarly (n : Nat) := endpoint (oneTime n) (oneTime n) 0
def allLate (n : Nat) := endpoint (oneTime n) (oneTime n) 1
def blockwise (n k : Nat) := Possible (allEarly n) k ∨ Possible (allLate n) k
def freely (n k : Nat) := attainable (oneTime n) (oneTime n) k

theorem ranks (n i : Nat) : (allEarly n).r i=0 ∧ (allLate n).r i=n := by
  change total n (fun _ => bit (0<0))=0 ∧ total n (fun _ => bit (0<1))=n
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [total,total,ih.1,ih.2];exact ⟨rfl,rfl⟩

theorem onlyEarly (n k : Nat) : Possible (allEarly n) k ↔ k=n := by
  rw [possible_iff,pointwise]
  constructor
  · rintro ⟨le,h⟩
    by_cases lt : k<n
    · have p := h k lt
      rw [(ranks _ _).1] at p;omega
    omega
  · rintro rfl;refine ⟨Nat.le_refl _,?_⟩
    intro i hi;rw [(ranks _ _).1];omega

theorem onlyLate (n k : Nat) : Possible (allLate n) k ↔ k=0 := by
  rw [possible_iff,pointwise]
  constructor
  · rintro ⟨le,h⟩
    by_cases pos : 0<n
    · have p := h 0 pos
      rw [(ranks _ _).2] at p;omega
    omega
  · rintro rfl;refine ⟨Nat.zero_le _,?_⟩
    intro i hi;rw [(ranks _ _).2];omega

theorem bucket (n k : Nat) : freely n k ↔ k≤n := by
  rw [freely,clockRange]
  change band (allEarly n) (allLate n) k ↔ _
  refine ⟨fun h => h.1, fun le => ⟨le,?_⟩⟩
  intro i hi;rw [(ranks _ _).1,(ranks _ _).2];omega
theorem blocks (n k : Nat) : blockwise n k ↔ k=n ∨ k=0 := by
  rw [blockwise,onlyEarly,onlyLate]
theorem test : freely 2 1 ∧ ¬blockwise 2 1 := by rw [bucket,blocks];decide
end Stamp
