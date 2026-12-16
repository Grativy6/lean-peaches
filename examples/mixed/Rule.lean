import Disagreements

namespace Mixed
open Finset ExactCut Seven MissingReply

/-- For small error budgets the address counts characterize every
shortest schedule. The side totals count questions away from the six landmarks. -/
structure Rule (m g : ℕ) (xs : List ℕ) : Prop where
  length : xs.length = 4*g
  leftQ : xs.count m = g
  rightQ : xs.count (3*m+1) = g
  front : xs.count 1 + (xs.count (2*m) + charge (high m) xs) = g
  back : xs.count (4*m) + (xs.count (2*m+1) + charge (low m) xs) = g
  payLow : charge (low m) xs ≤ xs.count (2*m)
  payHigh : charge (high m) xs ≤ xs.count (2*m+1)
  atEnds : g ≤ xs.count 1 + xs.count (4*m)

variable {m g e f : ℕ} {xs : List ℕ}

theorem necessary (hm : 5 ≤ m) (small : gap e f ≤ 3)
    (ok : solves m (m+1) xs e f) (len : xs.length = 4*gap e f) : Rule m (gap e f) xs := by
  have size : 3 ≤ m := by omega
  have h := tight size ok len
  obtain ⟨u,v⟩ := quarters hm ok h small
  obtain ⟨a,b⟩ := center_capacity size ok h
  exact ⟨len,u,v,h.ll,h.rr,a,b,(one_spare hm ok h small).2⟩

theorem ac (hm : 3 ≤ m) (rule : Rule m g xs) {r t : Finset ℕ}
    (hr : exactLoss (row m 0) r (m+1)) (ht : exactLoss (row m 2) t (m+1))
    (same : m ∈ r ↔ m ∈ t) (also : 3*m+1 ∈ r ↔ 3*m+1 ∈ t) :
    g ≤ charge (diff r t) xs := by
  rcases outer_cases hm hr ht same also with h|h|h|h|h
  · apply le_trans _ (mono h xs)
    unfold endsOnly
    rw [split_count,single]
    · exact rule.atEnds
    omega
  · apply le_trans _ (mono h xs)
    unfold centerWith
    have t1 := rule.back
    have t2 := rule.payLow
    rw [split_count,split_count,single] <;> omega
  · apply le_trans _ (mono h xs)
    unfold centerWith
    have t1 := rule.front
    have t2 := rule.payHigh
    rw [split_count,split_count,single] <;> omega
  · apply le_trans _ (mono h xs)
    rw [(unpack hm xs).2.1,rule.back]
  apply le_trans _ (mono h xs)
  rw [(unpack hm xs).1,rule.front]

theorem sufficient (hm : 3 ≤ m) (rule : Rule m (gap e f) xs) : solves m (m+1) xs e f := by
  apply (target_iff (@truth m (m+1)) label xs e f).mpr
  rintro ⟨⟨i,r⟩,hr⟩ ⟨⟨j,t⟩,ht⟩ ne
  change gap e f ≤ (xs.filter fun x => answer r x != answer t x).length
  rw [← actual]
  by_cases a : m ∈ r ↔ m ∈ t
  · by_cases b : 3*m+1 ∈ r ↔ 3*m+1 ∈ t
    · have same : i=1 ↔ j=1 := by
        rw [← noB (by omega : 2 ≤ m) (by omega) hr,← noB (by omega : 2 ≤ m) (by omega) ht,a,b]
      have pair : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) :=
        (by decide : ∀ i j : Model, (i=1 ↔ j=1) → i ≠ j →
          (i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) i j same ne
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ac hm rule hr ht a b
      rw [flip]
      exact ac hm rule ht hr a.symm b.symm
    rw [←rule.rightQ]
    exact individual b
  rw [←rule.leftQ]
  exact individual a

theorem classify (hm : 5 ≤ m) (small : gap e f ≤ 3) :
    (solves m (m+1) xs e f ∧ xs.length = 4*gap e f) ↔ Rule m (gap e f) xs :=
  ⟨fun h => necessary hm small h.1 h.2,fun h => ⟨sufficient (by omega) h,h.length⟩⟩
end Mixed
