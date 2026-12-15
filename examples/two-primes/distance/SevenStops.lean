import Laps
import Sharp
import Lift

/-! Reuse the public prime-signal theorem. Changing the source by a
whole period preserves the two questions but can change travel prices. -/
namespace PrimeWorkshop.Green
open CleanPeaches.FirstDifferent

/-- The large boards used for the lower bound need only the signals of
10 (Green), 13 (Quiet, odd), and 40 (Quiet, even). -/
theorem three_signals {n : ℕ} (i : Blocks.Index n) (q : Blocks.Candidate n) :
    Waiting.signal (Blocks.green i) = Waiting.signal 10 ∧
    Waiting.signal (Blocks.quiet q) = Waiting.signal (if q.2 then 40 else 13) := by
  constructor
  · exact Waiting.lift_signal _ _ (Blocks.even_green i).2
  · apply Waiting.lift_signal
    have h := (Blocks.signal q).2
    change Blocks.quiet q % 1463 = (if q.2 then 40 else 13) % 1463
    rw [h]
    split <;> decide

theorem three_requests : ∀ later : Bool,
    TwoVisits.packet later 10 = some false ∧ TwoVisits.packet later 13 = none ∧
    TwoVisits.packet later 40 = none := by decide +kernel

namespace Laps
theorem signal_match {f : Board} (h : Good f) (i : Name) :
    Waiting.signal (f i) = Waiting.signal (label i) := by
  apply Waiting.lift_signal
  have m := h.2.2.2.2.2.2.2.2 i
  change f i % 1463 = label i % 1463
  rw [m, Nat.mod_eq_of_lt ((by decide : ∀ j, label j < 1463) i)]

theorem three_with_signals (tests : Fin 3 → Query) :
    ∃ g : Board, Good g ∧ firstLoss g ≠ firstLoss anchor ∧
      (∀ i, Waiting.signal (g i) = Waiting.signal (anchor i)) ∧
      ∀ i, probe g (tests i) = probe anchor (tests i) := by
  obtain ⟨g,good,ne,h⟩ := three_fail tests
  exact ⟨g,good,ne,fun i => (signal_match good i).trans
    (signal_match anchor_ok.1 i).symm,h⟩
end Laps

namespace Shift

def move (x i : ℕ) := x + 1463*i

theorem same_signal (x i : ℕ) :
    Waiting.signal (move x i) = Waiting.signal x :=
  Waiting.lift_signal _ _ (by
    change (x + 1463*i) % 1463 = x % 1463
    simp)

def desk (i j k : ℕ) : Desk ℕ where
  base := 3
  leader := 13
  rest := [move 40 i, move 41 j, move 52 k, 90]
  l x := Waiting.gap 10 x - 3
  r x := Waiting.gap 94 x - 3
  cheap := by decide

def other (i j : ℕ) := if i = 0 then 40 else if j = 0 then 41 else 90

theorem member (i j k : ℕ) : other i j ∈ (desk i j k).rows := by
  simp only [Desk.rows,desk,other,move,List.mem_cons,List.not_mem_nil]
  split_ifs <;> omega

theorem exit_price (i j k : ℕ) :
    (desk i j k).leftCost (other i j) =
      if i = 0 then 54 else if j = 0 then 56 else 78 := by
  unfold Desk.leftCost Desk.start
  simp only [desk,Waiting.gap,other]
  split_ifs <;> decide

def choices (i j k : ℕ) : Desk.Choice (desk i j k) id where
  v := 90
  w := other i j
  vin := by simp [Desk.rows,desk]
  win := member i j k
  vdiff := by change (90 : ℕ) ≠ 13; decide
  wdiff := by
    change other i j ≠ 13
    unfold other
    split_ifs <;> decide
  atStart := by
    intro q mem dif
    change q ≠ 13 at dif
    simp only [Desk.rows,desk,List.mem_cons,List.not_mem_nil,or_false,move] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    all_goals simp [Desk.start,desk,Waiting.gap]
    all_goals omega
  onReturn := by
    intro q mem dif
    change q ≠ 13 at dif
    rw [exit_price]
    simp only [Desk.rows,desk,List.mem_cons,List.not_mem_nil,or_false,move] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [Desk.leftCost,Desk.start,desk,Waiting.gap]
    all_goals split_ifs <;> omega

theorem rates (i j k : ℕ) :
    (desk i j k).rate = 1 ∧ (desk i j k).bridge = 78 := by
  let D := desk i j k
  have minR : D.rate ≤ 1 := D.below D.r (q := 90) (by simp [D,desk,Desk.rows])
  have minB : D.bridge ≤ 78 :=
    D.below (fun x => D.r x + D.l x) (q := 13) (by simp [D,desk,Desk.rows])
  obtain ⟨p,hp,e⟩ := D.attained D.r
  obtain ⟨q,hq,f⟩ := D.attained (fun x => D.r x + D.l x)
  have r : 1 ≤ D.r p := by
    simp only [D,Desk.rows,desk,move,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp [D,desk,Waiting.gap] <;> omega
  have b : 78 ≤ D.r q + D.l q := by
    simp only [D,desk,Waiting.gap]
    omega
  exact ⟨minR.antisymm (r.trans e.le),minB.antisymm (b.trans f.le)⟩

/-- Lifting only the three interior candidates gives exactly three
behaviors, independent of how far the 52 row travels. -/
theorem curve (i j k n : ℕ) :
    Equivalent ((desk i j k).fare n) id (desk i j k).rows [13,90] ↔
      (if i = 0 then n < 54 else if j = 0 then n < 56 else True) := by
  let C := choices i j k
  have e : C.direct = 76 := by
    change (desk i j k).leftCost 90 - 2*((desk i j k).start 90) = 76
    norm_num [desk,Desk.leftCost,Desk.start,Waiting.gap]
  have s : C.margin = (if i = 0 then 52 else if j = 0 then 54 else 76) := by
    change (desk i j k).leftCost (other i j) - 2*1 = _
    rw [exit_price]
    split_ifs <;> decide
  change Equivalent _ _ _ [(desk i j k).leader,C.v] ↔ _
  rw [C.cutoff, (rates i j k).1, (rates i j k).2, e,s,Nat.div_one]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj]

/-- When later visits start at Quiet, the original chapter's exact result
also checks the unshifted side of our comparison. -/
theorem crosscheck (word : List Bool) :
    Equivalent ((desk 0 0 0).fare (Waiting.swaps false word)) id (desk 0 0 0).rows [13,90] ↔
    Equivalent (Waiting.fare 30 word) id (Waiting.locations 30 false) (Waiting.pair 30) := by
  rw [curve,Waiting.exact_switch 30 (by decide)]
  simp

end Shift

#print axioms three_signals
#print axioms three_requests
#print axioms Laps.three_with_signals
#print axioms Shift.same_signal
#print axioms Shift.curve
#print axioms Shift.crosscheck
end PrimeWorkshop.Green
