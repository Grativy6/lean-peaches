import SevenSwaps

/- What can a reader of the binary count distinguish? The only side
   information is SevenCandidate. Positions start at zero, low bit first. -/
namespace Window.Warning
open Window.K

theorem seven_tie : ways 15 7 = 16384 ∧ ways 41 7 = 27840518 ∧
    ways 15 7 % 4096 = 0 ∧ ways 41 7 % 4096 = 6 := by
  rw [seven_count 15,seven_count 41]
  decide +kernel

theorem three_reads (n : Nat) (h : SevenCandidate n) :
    (Extra n 7 ↔ pairClear (ways n 7) ∧ (ways n 7).testBit 1 = false) ∧
    (Extra n 7 ↔ pairClear (ways n 7) ∧ (ways n 7).testBit 2 = false) := by
  rw [seven_iff,seven_pair n h]
  obtain ⟨a,b,_⟩ := seven_tie
  by_cases p : n = 15
  · subst n; rw [a]; decide
  by_cases q : n = 41
  · subst n; rw [b]; decide
  simp [p,q]

-- Ten losing candidates suffice to refute every possible pair of queries.
private def witness (k : Fin 10) : Nat :=
  match k.val with
  | 0 => 19 | 1 => 20 | 2 => 23 | 3 => 27 | 4 => 29
  | 5 => 39 | 6 => 41 | 7 => 47 | 8 => 55 | _ => 104

private def sample (k : Fin 10) := countAt (witness k + 1)
private theorem witness_ok : ∀ k : Fin 10, SevenCandidate (witness k) ∧
    witness k ≠ 15 ∧ sample k < 2^35 := by decide +kernel

-- Counts in the witness list are below 2^35. Index 35 therefore
-- represents every higher position, including arbitrarily large ones.
private def place (i : Nat) : Fin 36 := ⟨min i 35,by omega⟩
private theorem clip (x i : Nat) (h : x < 2^35) :
    x.testBit i = x.testBit (place i).val := by
  by_cases hi : i ≤ 35
  · simp [place, Nat.min_eq_left hi]
  · have big := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 35 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h big)]
    have eq : (place i).val = 35 := Nat.min_eq_right (by omega)
    rw [eq,Nat.testBit_lt_two_pow h]

set_option maxHeartbeats 3000000 in
private theorem table : ∀ i j : Fin 36, ∃ k : Fin 10,
    (16384:Nat).testBit i.val = (sample k).testBit i.val ∧
    (16384:Nat).testBit j.val = (sample k).testBit j.val := by decide +kernel

theorem two_read_collision (i j : Nat) :
    ∃ n, SevenCandidate n ∧ ¬ Extra n 7 ∧
      (ways 15 7).testBit i = (ways n 7).testBit i ∧
      (ways 15 7).testBit j = (ways n 7).testBit j := by
  obtain ⟨k,a,b⟩ := table (place i) (place j)
  obtain ⟨cand,loss,small⟩ := witness_ok k
  refine ⟨witness k,cand,by rw [seven_iff]; exact loss,?_⟩
  rw [seven_tie.1,seven_count (witness k)]
  change (16384:Nat).testBit i = (sample k).testBit i ∧
      (16384:Nat).testBit j = (sample k).testBit j
  rw [clip 16384 i (by decide),clip 16384 j (by decide),clip _ i small,clip _ j small]
  exact ⟨a,b⟩

-- The second position may depend on the first answer. Following the
-- path taken by 15 produces a losing row with exactly the same path.
theorem no_two_reader (i : Nat) (next : Bool → Nat) (read : Bool → Bool → Prop) :
    ¬ ∀ n, SevenCandidate n →
      (let x := ways n 7
       let first := x.testBit i
       read first (x.testBit (next first)) ↔ Extra n 7) := by
  intro works
  have yes := (works 15 (by decide)).mpr (halfway 7)
  obtain ⟨n,cand,bad,a,b⟩ := two_read_collision i (next ((ways 15 7).testBit i))
  apply bad
  apply (works n cand).mp
  rw [← a, ← b]
  exact yes

#print axioms seven_tie
#print axioms three_reads
#print axioms two_read_collision
#print axioms no_two_reader
end Window.Warning
