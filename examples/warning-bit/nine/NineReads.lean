import NineSwaps

/- A separate question about the count S. The reader knows the divisor
   promise but does not see n, the length of S, or any other part of S.
   Reads are of raw bits, indexed from zero. -/
namespace Window.Warning.Probes
open Window.K

def triple (x : Nat) : Prop :=
  x.testBit 7 = false ∧ x.testBit 10 = false ∧ x.testBit 19 = false
def short (x : Nat) : Prop :=
  x.testBit 7 = false ∧ x.testBit 10 = false ∧ x.testBit 14 = false
instance (x : Nat) : Decidable (triple x) := by unfold triple; infer_instance
instance (x : Nat) : Decidable (short x) := by unfold short; infer_instance

set_option maxHeartbeats 4000000 in
private theorem answers : ∀ d : Fin 379, 0 < d.val → d.val ∣ 7560 →
    let n := 7560 / d.val - 1
    (triple (nineCount n) ↔ n = 19) ∧
    (short (nineCount n) ↔ n = 19 ∨ n = 27) ∧
    ((short (nineCount n) ∧ (nineCount n).testBit 2 = false) ↔ n = 19) := by
  decide +kernel

theorem read_nine (n : Nat) (h : NineCandidate n) :
    (triple (ways n 9) ↔ Extra n 9) ∧
    (short (ways n 9) ↔ n = 19 ∨ n = 27) ∧
    ((short (ways n 9) ∧ (ways n 9).testBit 2 = false) ↔ Extra n 9) := by
  obtain ⟨d,lo,div,eq⟩ := nine_index n h
  have a := answers d lo div
  rw [eq,Nat.add_sub_cancel] at a
  rw [nine_count,nine_iff]
  exact a

-- These are subsets of the 49 losing candidates. Each row is checked
-- against the exact binomial count. No claim of minimal witness sets.
private def p2 (k : Fin 10) : Nat :=
  match k.val with
  | 0 => 20 | 1 => 23 | 2 => 26 | 3 => 27 | 4 => 34
  | 5 => 39 | 6 => 41 | 7 => 44 | 8 => 55 | _ => 89

private def p3 (k : Fin 16) : Nat :=
  match k.val with
  | 0 => 26 | 1 => 27 | 2 => 29 | 3 => 39 | 4 => 41 | 5 => 53
  | 6 => 69 | 7 => 71 | 8 => 107 | 9 => 119 | 10 => 125 | 11 => 134
  | 12 => 167 | 13 => 269 | 14 => 539 | _ => 755

private theorem first : nineCount 19 = 262144 := by decide +kernel
private theorem ok2 : ∀ k, NineCandidate (p2 k) ∧ p2 k ≠ 19 ∧ nineCount (p2 k) < 2^40 := by
  decide +kernel
private theorem ok3 : ∀ k, NineCandidate (p3 k) ∧ p3 k ≠ 19 := by decide +kernel

private def place (i : Nat) : Fin 41 := ⟨min i 40,by omega⟩
private theorem clip (x i : Nat) (h : x < 2^40) :
    x.testBit i = x.testBit (place i).val := by
  by_cases hi : i ≤ 40
  · simp [place, Nat.min_eq_left hi]
  · have big := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 40 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h big)]
    have eq : (place i).val = 40 := Nat.min_eq_right (by omega)
    rw [eq,Nat.testBit_lt_two_pow h]

set_option maxHeartbeats 5000000 in
private theorem pairs : ∀ i j : Fin 41, ∃ k : Fin 10,
    (262144:Nat).testBit i.val = (nineCount (p2 k)).testBit i.val ∧
    (262144:Nat).testBit j.val = (nineCount (p2 k)).testBit j.val := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem triples : ∀ i j l : Fin 19, ∃ k : Fin 16,
    (262144:Nat).testBit i.val = (nineCount (p3 k)).testBit i.val ∧
    (262144:Nat).testBit j.val = (nineCount (p3 k)).testBit j.val ∧
    (262144:Nat).testBit l.val = (nineCount (p3 k)).testBit l.val := by decide +kernel

theorem pair_collision (i j : Nat) :
    ∃ n, NineCandidate n ∧ ¬ Extra n 9 ∧
      (ways 19 9).testBit i = (ways n 9).testBit i ∧
      (ways 19 9).testBit j = (ways n 9).testBit j := by
  obtain ⟨k,a,b⟩ := pairs (place i) (place j)
  obtain ⟨cand,loss,small⟩ := ok2 k
  refine ⟨p2 k,cand,by rw [nine_iff]; exact loss,?_⟩
  rw [nine_count,nine_count,first,clip 262144 i (by decide),clip 262144 j (by decide),
    clip _ i small,clip _ j small]
  exact ⟨a,b⟩

theorem triple_collision (i j l : Fin 19) :
    ∃ n, NineCandidate n ∧ ¬ Extra n 9 ∧
      (ways 19 9).testBit i.val = (ways n 9).testBit i.val ∧
      (ways 19 9).testBit j.val = (ways n 9).testBit j.val ∧
      (ways 19 9).testBit l.val = (ways n 9).testBit l.val := by
  obtain ⟨k,a⟩ := triples i j l
  refine ⟨p3 k,(ok3 k).1,by rw [nine_iff]; exact (ok3 k).2,?_⟩
  rw [nine_count,nine_count,first]
  exact a

-- Follow the sequence of requests actually made on the winning input.
theorem no_pair (i : Nat) (next : Bool → Nat) (read : Bool → Bool → Prop) :
    ¬ ∀ n, NineCandidate n →
      (let x := ways n 9
       let a := x.testBit i
       read a (x.testBit (next a)) ↔ Extra n 9) := by
  intro works
  have yes := (works 19 (by decide)).mpr (halfway 9)
  obtain ⟨n,cand,bad,a,b⟩ := pair_collision i (next ((ways 19 9).testBit i))
  apply bad
  apply (works n cand).mp
  rw [← a, ← b]
  exact yes

theorem no_low_triple (i : Fin 19) (next : Bool → Fin 19)
    (last : Bool → Bool → Fin 19) (read : Bool → Bool → Bool → Prop) :
    ¬ ∀ n, NineCandidate n →
      (let x := ways n 9
       let a := x.testBit i.val
       let b := x.testBit (next a).val
       read a b (x.testBit (last a b).val) ↔ Extra n 9) := by
  intro works
  have yes := (works 19 (by decide)).mpr (halfway 9)
  let x := ways 19 9
  let a := x.testBit i.val
  let b := x.testBit (next a).val
  obtain ⟨n,cand,bad,u,v,w⟩ := triple_collision i (next a) (last a b)
  apply bad
  apply (works n cand).mp
  rw [← u, ← v, ← w]
  exact yes

#print axioms read_nine
#print axioms pair_collision
#print axioms triple_collision
#print axioms no_pair
#print axioms no_low_triple
end Window.Warning.Probes
