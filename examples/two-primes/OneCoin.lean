import ReturnPath
import Sheets

/-! A matching strategy. A question names one of two cuts of the eight
possible answers. Every tied reading makes a request. Only one tosses a coin. -/
namespace PrimeWorkshop.ReturnPath
open Triangle Eleven

def emptyNine (x : ℕ) : Bool := [2,3,6,9,10,11,12,14,16].contains x

def question (r : Reading) (coin : Bool) : Bool :=
  if r.2.1 = 5 then coin else emptyNine r.2.2

def possible (r : Reading) (q : Bool) : Prop :=
  r.2.1 = 5 ∨ emptyNine r.2.2 = q

def respond (q : Bool) (g : Answer) : Bool :=
  if q then g.1 else
    [ (false,false,true), (true,false,false), (true,false,true), (true,true,false) ].contains g

theorem coins (r : Reading) (q : Bool) : possible r q ↔ ∃ c, question r c = q := by
  unfold possible question
  by_cases h : r.2.1 = 5
  · exact ⟨fun _ => ⟨q,by simp [h]⟩,fun _ => Or.inl h⟩
  · simp [h]

theorem good : Correct possible respond := by
  have all : calls.all (fun a => calls.all (fun b =>
      if raw a == raw b && answer a != answer b then
        [true,false].all fun c => respond (question (raw a) c) (answer a) !=
          respond (question (raw a) c) (answer b)
      else true)) = true := by decide +kernel
  intro a ca b cb e ne q h
  obtain ⟨c,rfl⟩ := (coins _ _).mp h
  have pair := List.all_eq_true.mp (List.all_eq_true.mp all a ca) b cb
  have k : (raw a == raw b && answer a != answer b) = true := by simp [e,ne]
  rw [ite_eq_left k] at pair
  exact bne_iff_ne.mp (List.all_eq_true.mp pair c (by cases c <;> simp))

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The toss is triggered by an original column with exactly one dot. -/
theorem toss (d : ℕ) : (raw d).2.1 = 5 ↔ count 11 d 4 = 1 := by
  change d^2%11 = 5 ↔ legendreSym 11 (rhs d 4) + 1 = 1
  rw [show d^2%11 = 5 ↔ d^2 ≡ 5 [MOD 11] by rfl,← ZMod.natCast_eq_natCast_iff,
    add_eq_right,legendreSym.eq_zero_iff]
  unfold rhs
  push_cast
  have tie : (5 : ZMod 11) = 4^2 := by decide
  rw [tie]
  constructor
  · intro e
    rw [e]
    ring
  · intro e
    apply mul_right_cancel₀ (show (4:ZMod 11) ≠ 0 by decide)
    linear_combination -e

theorem empty (d : ℕ) : emptyNine (raw d).2.2 ↔ count 19 d 9 = 0 := by
  have factor : legendreSym 19 (rhs d 9) = legendreSym 19 (9^3 - (↑(d^2%19 : ℕ) : ℤ)*9) := by
    unfold rhs legendreSym
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_mod,
      Nat.cast_pow]
  unfold count
  rw [factor]
  change emptyNine (d^2%19) = true ↔ _
  have := Nat.mod_lt (d^2) (by decide : 0 < 19)
  interval_cases d^2%19 <;> norm_num [emptyNine]

/-- The 16 caller states are tested together, including the second A-C tie. -/
def compatible (d b : ℕ) (q : Bool) : Bool :=
  b != d && answer b == answer d &&
  (decide ((raw b).2.1 = 5) || emptyNine (raw b).2.2 == q)

theorem neighbors (d : ℕ) (q : Bool) :
    Other possible d q ↔ (calls.any fun b => compatible d b q) := by
  simp [Other,compatible,possible,and_assoc]

theorem leak (d : ℕ) (hd : d ∈ calls) (c : Bool) :
    ¬ Other possible d (question (raw d) c) ↔
      d = 39 ∨ (d = 29 ∧ c = false) ∨ (d = 48 ∧ c = true) := by
  rw [neighbors]
  have proof : ∀ x ∈ calls, ∀ t : Bool,
      ¬ (calls.any fun b => compatible x b (question (raw x) t)) = true ↔
      x = 39 ∨ (x = 29 ∧ t = false) ∨ (x = 48 ∧ t = true) := by decide +kernel
  exact proof d hd c

end PrimeWorkshop.ReturnPath
