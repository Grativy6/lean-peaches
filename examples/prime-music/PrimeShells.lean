import PrimeRhythm

/- Which original unit steps still count at depth d?
The source interval is always (a,b]. No time or quantum dynamics is assumed. -/
namespace PrimeShells
open SixBeats PrimeRhythm

def layer : Nat → Nat → Nat
  | 0, n => n
  | d+1, n => count (layer d n)

def chord : Nat → Track
  | 0 => fun n => decide (0 < n)
  | d+1 => together (chord d)

theorem count_commutes (d n : Nat) : layer d (count n) = count (layer d n) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [layer, ih]

theorem voice_value (d n : Nat) : voice d n = prime (layer d n) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    change voice d (count n) = prime (count (layer d n))
    rw [ih, count_commutes]

theorem chord_tally (d n : Nat) : tally (chord d) (n+1) = layer d n := by
  induction d with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [tick, ih]
      simp [chord,layer]
  | succ d ih =>
    rw [chord,count_together,ih,layer]

theorem next_voice (d n : Nat) : high (chord d) n = voice d n := by
  rw [high,chord_tally,voice_value]

theorem all_sound (d n : Nat) :
    chord d n = true ↔ 0 < n ∧ ∀ i, i < d → voice i n = true := by
  induction d with
  | zero => simp [chord]
  | succ d ih =>
    rw [chord,together,Bool.and_eq_true,ih,next_voice]
    constructor
    · rintro ⟨⟨p,h⟩,v⟩
      refine ⟨p,fun i l => ?_⟩
      by_cases e : i=d
      · exact e.symm ▸ v
      · exact h i (by omega)
    · rintro ⟨p,h⟩
      exact ⟨⟨p,fun i l => h i (by omega)⟩,h d (by omega)⟩

/-- Keep the right endpoint of each original unit that survives. -/
def marks (d a b : Nat) := (List.range' (a+1) (b-a)).filter (chord d)

theorem membership (d a b n : Nat) :
    n ∈ marks d a b ↔ a < n ∧ n ≤ b ∧ ∀ i, i < d → voice i n = true := by
  rw [marks,List.mem_filter,List.mem_range',all_sound]
  constructor
  · rintro ⟨⟨i,u,e⟩,_,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨l,u,h⟩
    exact ⟨⟨n-a-1,by omega,by omega⟩,by omega,h⟩

theorem mark_balance (d a k : Nat) :
    (marks d a (a+k)).length + layer d a = layer d (a+k) := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    rw [marks,Nat.add_sub_cancel_left,List.range'_concat,List.filter_append,
        List.length_append,Nat.one_mul,show a+1+k=a+k+1 by omega]
    rw [marks,Nat.add_sub_cancel_left] at ih
    rw [show a+(k+1)=a+k+1 by omega,← chord_tally d (a+k+1),tick,chord_tally]
    cases h : chord d (a+k+1) <;> simp [h] <;> omega

theorem surviving_distance {a b : Nat} (ab : a ≤ b) (d : Nat) :
    (marks d a b).length = layer d b - layer d a := by
  have h := mark_balance d a (b-a)
  rw [Nat.add_sub_of_le ab] at h
  omega

theorem one_more (d a b : Nat) :
    marks (d+1) a b = (marks d a b).filter (voice d) := by
  unfold marks
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  rw [chord,together,next_voice,Bool.and_comm]

theorem once_lost {a b d : Nat} (empty : marks d a b = []) (k : Nat) :
    marks (d+k) a b = [] := by
  induction k with
  | zero => exact empty
  | succ k ih => rw [← Nat.add_assoc,one_more,ih]; rfl

/-- The last original hit through n. This is a choice of representative. -/
def anchor (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if chord d (n+1) then n+1 else anchor d n

theorem same_reading (d n : Nat) : layer d (anchor d n) = layer d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anchor]
    split
    · rfl
    next h =>
      rw [ih,← chord_tally d (n+1),tick,chord_tally]
      simp [h]

theorem anchor_twice (d n : Nat) : anchor d (anchor d n) = anchor d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anchor]
    split
    next h => rw [anchor]; simp [h]
    next => exact ih

/-- The two rules can disagree about where to continue even though they
produce the same reading immediately after the projection. -/
theorem snap_back {d n : Nat} (on : chord d n = true) (gap : chord d (n+1) = false) :
    anchor d (n+1) = n := by
  rw [anchor]
  cases n with
  | zero => simp [gap, anchor]
  | succ n => simp [gap, anchor, on]

def walk (restore : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => restore (walk restore s k + 1)

theorem read_only (s k : Nat) : walk id s k = s+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk,ih]; rfl

theorem restored (r : Nat → Nat) (s : Nat) (h : r (s+1) = s) (k : Nat) :
    walk r s k = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk,ih,h]

theorem opening : marks 2 4 31 = [5,11,17,31] := by decide

theorem lost_on_three :
    marks 2 5 11 = [11] ∧ marks 2 11 17 = [17] ∧
    marks 3 5 11 = [11] ∧ marks 3 11 17 = [] ∧
    voice 3 11 = true ∧ voice 3 17 = true := by decide

theorem hold_seventeen (k : Nat) : walk (anchor 2) 17 k = 17 :=
  restored (anchor 2) 17 (snap_back (by decide) (by decide)) k

theorem split_at_14 :
    (∀ k : Fin 14, layer 2 (walk id 17 k.val) = layer 2 (walk (anchor 2) 17 k.val)) ∧
    walk id 17 14 = 31 ∧ layer 2 (walk id 17 14) = 5 ∧
    walk (anchor 2) 17 14 = 17 ∧ layer 2 (walk (anchor 2) 17 14) = 4 := by
  decide +kernel
end PrimeShells

#print axioms PrimeShells.membership
#print axioms PrimeShells.surviving_distance
#print axioms PrimeShells.hold_seventeen
#print axioms PrimeShells.split_at_14
