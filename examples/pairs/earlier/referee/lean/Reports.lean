import Causes
namespace Clerk
open Thumb

/-- Exact mode must recognize contradictions. Live mode promises a fit. -/
def needed (exactMode : Bool) (k : Nat) (z : Tags) (v : Board) :=
  exactMode = true ∨ ∃ b, truth k z v b
def visible (d w : Nat) (v : Board) := v.length = d+w ∧ blanks v=w
def works (e : Bool) (d w k s m a : Nat) (send : Tags → Nat) (read : Nat → Board → Bool → Bool) :=
  ∀ z, allowed w k s m z → send z < a ∧ ∀ v, visible d w v → needed e k z v →
    ∀ b, read (send z) v b = true ↔ truth k z v b
def can (e : Bool) (d w k s m a : Nat) := ∃ send read, works e d w k s m a send read

def floorAt (e : Bool) (d : Nat) := if e then 0 else d/2
def level (d k r : Nat) := min d (k-r)
def signal (e : Bool) (d k r : Nat) := max (floorAt e d) (level d k r)
def lo (e : Bool) (d w k : Nat) := signal e d k (high w k)
def hi (e : Bool) (d w k s m : Nat) := signal e d k (low w s m)
def price (e : Bool) (d w k s m : Nat) :=
  if low w s m ≤ high w k then hi e d w k s m - lo e d w k + 1 else 0
def encode (e : Bool) (d w k : Nat) (z : Tags) := signal e d k (spent z) - lo e d w k
def decode (e : Bool) (d w k j : Nat) (v : Board) (b : Bool) :=
  decide (votes (!b) v ≤ j + lo e d w k)

variable {e : Bool} {d w k s m a : Nat} {z : Tags} {v : Board}

theorem board_cost (ok : allowed w k s m z) (base : visible d w v) (b : Bool) :
    truth k z v b ↔ votes (!b) v ≤ level d k (spent z) := by
  have r := tally v
  rw [truth_iff b (ok.1.trans base.2.symm)]
  have q := ok.2.1
  unfold visible at base
  unfold level
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem collapse (ok : allowed w k s m z) (base : visible d w v) (p : needed e k z v)
    (b : Bool) : truth k z v b ↔ votes (!b) v ≤ signal e d k (spent z) := by
  rw [board_cost ok base]
  unfold signal floorAt
  rcases p with rfl|⟨c,t⟩
  · simp
  · rw [board_cost ok base] at t
    have sum := tally v
    unfold visible at base
    cases b <;> cases c <;> cases e <;> simp only [Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false] at * <;> omega

theorem signal_bounds (e : Bool) (d : Nat) (ok : allowed w k s m z) :
    lo e d w k ≤ signal e d k (spent z) ∧ signal e d k (spent z) ≤ hi e d w k s m := by
  have := limits ok
  unfold lo hi signal level
  omega

theorem upper (h : price e d w k s m ≤ a) :
    works e d w k s m a (encode e d w k) (decode e d w k) := by
  intro z ok
  have r := limits ok
  have p := signal_bounds e d ok
  unfold encode
  constructor
  · unfold price at h
    split at h <;> omega
  · intro v base seen b
    unfold decode
    rw [decide_eq_true_eq, Nat.sub_add_cancel p.1]
    exact (collapse ok base seen b).symm

/-- Every level above the collapse point can be attained. -/
def source (w k s m x : Nat) := prepared w s m (min (high w k) (k-x))

theorem realize {x : Nat} (nonempty : low w s m ≤ high w k)
    (l : lo e d w k ≤ x) (h : x ≤ hi e d w k s m) (split : floorAt e d < hi e d w k s m) :
    allowed w k s m (source w k s m x) ∧ level d k (spent (source w k s m x)) = x := by
  unfold lo signal level at l
  unfold hi signal level at h split
  have u := prepare (w:=w) (k:=k) (s:=s) (m:=m)
    (r:=min (high w k) (k-x)) (by omega) (by omega)
  unfold source
  refine ⟨u.1,?_⟩
  rw [u.2]
  unfold level
  omega

theorem different {x y : Nat} {send : Tags → Nat} {read : Nat → Board → Bool → Bool}
    (good : works e d w k s m a send read)
    (nonempty : low w s m ≤ high w k)
    (l : lo e d w k ≤ x) (lt : x < y) (u : y ≤ hi e d w k s m) :
    send (source w k s m x) ≠ send (source w k s m y) := by
  have p : floorAt e d ≤ x := Nat.le_trans (Nat.le_max_left _ _) l
  have h : floorAt e d < hi e d w k s m := by omega
  obtain ⟨b1,t1⟩ := realize nonempty l (by omega : x ≤ hi e d w k s m) h
  obtain ⟨b2,t2⟩ := realize nonempty (by omega : lo e d w k ≤ y) u h
  have yd : y ≤ d := by unfold level at t2;omega
  let v := panel y (d-y) w
  obtain ⟨yes,no,emp,len⟩ := panel_counts y (d-y) w
  have base : visible d w v := ⟨by unfold v;omega,emp⟩
  have seen1 : needed e k (source w k s m x) v := by
    cases e with
    | true => exact Or.inl rfl
    | false =>
      refine Or.inr ⟨true,(board_cost b1 base true).mpr ?_⟩
      change votes false (panel y (d-y) w) ≤ _
      rw [no,t1]
      change d/2 ≤ x at p
      omega
  have seen2 : needed e k (source w k s m y) v :=
    Or.inr ⟨false,(board_cost b2 base false).mpr (by rw [t2];exact Nat.le_of_eq yes)⟩
  intro eq
  have diff := (good _ b1).2 v base seen1 false
  rw [eq,(good _ b2).2 v base seen2 false,board_cost b1 base,board_cost b2 base,t1,t2] at diff
  change votes true (panel y (d-y) w) ≤ y ↔ votes true (panel y (d-y) w) ≤ x at diff
  rw [yes] at diff
  omega
end Clerk
