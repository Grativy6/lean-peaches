import Std

namespace LocalTest

/-- Candidate onsets within a single bar. These are offsets, not observed primes. -/
def outer : List Nat :=
  [0,22,24,52,60,78,82,94,112,118,130,132,144,154,160,192,210,228,232,234,244,
   250,262,264,270,280,288,294,300,322,354,358,372,418,430,432,438,468,484,490,508,522]

def middle : List Nat := [0,10,12,22,30,40]
def inner : List Nat := [0]

def three (w : Nat) (xs : List Nat) :=
  xs ++ xs.map (fun i => i+w) ++ xs.map (fun i => i+w+w)

/-- A hole in the residues of the designated hits. Shifting the origin by
the negative of this residue avoids zero modulo d. -/
def hole (xs : List Nat) (d : Nat) := ∃ a : Nat, a < d ∧ ∀ i ∈ xs, i % d ≠ a

def search (xs : List Nat) (d : Nat) :=
  (List.range d).any fun a => xs.all fun x => x % d != a

theorem hole_of_search {xs : List Nat} {d : Nat} (h : search xs d = true) : hole xs d := by
  simpa [search, List.any_eq_true, List.mem_range,List.all_eq_true,hole] using h

theorem pigeonhole (xs : List Nat) (d : Nat) (h : xs.length < d) : hole xs d := by
  apply Classical.byContradiction
  intro n
  have sub : List.range d ⊆ xs.map (fun x => x%d) := by
    intro a ha
    apply Classical.byContradiction
    intro outside
    apply n
    refine ⟨a, List.mem_range.mp ha, ?_⟩
    intro i hi eq
    exact outside (List.mem_map.mpr ⟨i,hi,eq⟩)
  have bound := List.nodup_range.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at bound
  omega

theorem layout :
    (three 630 outer).length = 126 ∧ (three 630 outer).Nodup ∧
    (three 42 middle).length = 18 ∧ (three 42 middle).Nodup ∧
    (three 6 inner).length = 3 ∧ (three 6 inner).Nodup ∧
    (∀ i ∈ outer, i < 630) ∧ (∀ i ∈ middle, i < 42) ∧ (∀ i ∈ inner, i < 6) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem short_search : ∀ i : Fin 125,
    search (three 630 outer) (i.val+2) = true ∧
    search (three 42 middle) (i.val+2) = true ∧
    search (three 6 inner) (i.val+2) = true := by decide +kernel

/-- The three sets are considered independently. This does not identify
s, count s, or count (count s), and does not produce any prime tuple. -/
theorem every_divisor (d : Nat) (hd : 2 ≤ d) :
    hole (three 630 outer) d ∧ hole (three 42 middle) d ∧ hole (three 6 inner) d := by
  by_cases h : d ≤ 126
  · have q := short_search ⟨d-2,by omega⟩
    simp only [Nat.sub_add_cancel hd] at q
    exact ⟨hole_of_search q.1,hole_of_search q.2.1,hole_of_search q.2.2⟩
  · have := layout
    exact ⟨pigeonhole _ _ (by omega),pigeonhole _ _ (by omega),pigeonhole _ _ (by omega)⟩

end LocalTest
#print axioms LocalTest.every_divisor
