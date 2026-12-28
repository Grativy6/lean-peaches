import CallSheet
open RunNames BlindTables SecondPeak OneMoreBit CallSheet
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

abbrev Bands := List Row
def linesAt (b : Nat) : Nat → Bands
  | 0 => []
  | i+1 => [RootC i,RootD i,Length b i]::linesAt b i

def ticket (b k x n w hi bits c d : Nat) (ls : Bands) (ok : Bool) : Prop :=
  Closed b k ∧ AtRoot k=(c,d) ∧ linesAt b k=ls ∧
  different (Book b k) ∧ (∀ h j,seat (h,j) (Book b k) ↔ Callback b h j) ∧
  cards (Book b k)=n ∧ Baseline b k=w ∧ hi=2*w ∧
  (∀ t, Invoice b k t ↔ w≤t ∧ t≤hi) ∧ (Invoice b k x ↔ ok=true) ∧
  (∀ l, WholeFile b k l ↔ n≤l) ∧ (∀ l, Width b k l ↔ bits≤l)

private theorem minimal (w bits : Nat) (bound : decide (w<2^bits)=true)
    (prev : (decide (bits=0) || decide (2^(bits-1)≤w))=true) (l : Nat) :
    w+1≤2^l ↔ bits≤l := by
  have k : w<2^bits := of_decide_eq_true bound
  simp only [Bool.or_eq_true,decide_eq_true_eq] at prev
  constructor
  · intro p
    by_cases e : l<bits
    · have t := Nat.pow_le_pow_right (by decide : 0<2) (show l≤bits-1 by omega)
      omega
    · omega
  · intro p
    exact Nat.le_trans k (Nat.pow_le_pow_right (by decide) p)

private theorem certify (b k x n w hi bits c d : Nat) (ls : Bands) (ok : Bool) (cut : Nat)
    (next : AtRoot k=(c,d)) (a : decide (cut≤c)=true) (z : decide (b<2*(cut*cut))=true)
    (g : linesAt b k=ls) (l : Count b k=n) (m : Baseline b k=w) (u : hi=2*w)
    (bound : decide (w<2^bits)=true) (prev : (decide (bits=0) || decide (2^(bits-1)≤w))=true)
    (v : (decide (w≤x) && decide (x≤hi))=ok) :
    ticket b k x n w hi bits c d ls ok := by
  have r : RootC k=c := congrArg left next
  have e : cut≤RootC k := r.symm ▸ of_decide_eq_true a
  have stop : Closed b k :=
    Nat.lt_of_lt_of_le (of_decide_eq_true z) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul e e))
  have j (t : Nat) : Invoice b k t ↔ w≤t ∧ t≤hi := by
    rw [u,←m];exact joint_law b k t
  refine ⟨stop,next,g,once_law b k,fun h j => everything_law b k h j stop,
    Eq.trans (roster_law _ _) l,m,u,j,?_,?_,?_⟩
  · rw [j x,←v,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  · intro y;rw [←l];exact individual_bits_law b k y
  · intro y
    rw [←m] at bound prev
    exact (joint_bits_law b k y).trans (minimal _ bits bound prev y)

private theorem receipt (b k x : Nat) (path : Row)
    (a : total path=Count b k) (d : (path.all fun q => decide (q≤1))=true)
    (f : Bill b k path=x) : inRoll path (Ways b k x) := by
  apply (statements_law _ _ _ _).mpr
  simp only [List.all_eq_true,decide_eq_true_eq] at d
  exact ⟨(shapes_law _ _).mpr ⟨a,d⟩,f⟩
theorem case_0 : ticket 512 1 42 7 28 56 5 35 49 [[6, 8, 7]] true := by
  exact certify 512 1 42 7 28 56 5 35 49 [[6, 8, 7]] true 17 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_0 : inRoll [1, 1, 0, 0, 0, 0, 1] (Ways 512 1 42) := by
  exact receipt 512 1 42 [1, 1, 0, 0, 0, 0, 1] rfl rfl rfl
theorem case_1 : ticket 512 1 28 7 28 56 5 35 49 [[6, 8, 7]] true := by
  exact certify 512 1 28 7 28 56 5 35 49 [[6, 8, 7]] true 17 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_1 : inRoll [0, 0, 0, 0, 0, 0, 0] (Ways 512 1 28) := by
  exact receipt 512 1 28 [0, 0, 0, 0, 0, 0, 0] rfl rfl rfl
theorem case_2 : ticket 512 1 56 7 28 56 5 35 49 [[6, 8, 7]] true := by
  exact certify 512 1 56 7 28 56 5 35 49 [[6, 8, 7]] true 17 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_2 : inRoll [1, 1, 1, 1, 1, 1, 1] (Ways 512 1 56) := by
  exact receipt 512 1 56 [1, 1, 1, 1, 1, 1, 1] rfl rfl rfl
theorem case_3 : ticket 512 1 57 7 28 56 5 35 49 [[6, 8, 7]] false := by
  exact certify 512 1 57 7 28 56 5 35 49 [[6, 8, 7]] false 17 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_4 : ticket 0 0 0 0 0 0 0 6 8 [] true := by
  exact certify 0 0 0 0 0 0 0 6 8 [] true 1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_4 : inRoll [] (Ways 0 0 0) := by
  exact receipt 0 0 0 [] rfl rfl rfl
theorem case_5 : ticket 71 0 1 0 0 0 0 6 8 [] false := by
  exact certify 71 0 1 0 0 0 0 6 8 [] false 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem case_6 : ticket 72 1 2 1 1 2 1 35 49 [[6, 8, 1]] true := by
  exact certify 72 1 2 1 1 2 1 35 49 [[6, 8, 1]] true 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_6 : inRoll [1] (Ways 72 1 2) := by
  exact receipt 72 1 2 [1] rfl rfl rfl
theorem case_7 : ticket 144 1 4 2 3 6 2 35 49 [[6, 8, 2]] true := by
  exact certify 144 1 4 2 3 6 2 35 49 [[6, 8, 2]] true 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_7 : inRoll [0, 1] (Ways 144 1 4) := by
  exact receipt 144 1 4 [0, 1] rfl rfl rfl
theorem case_8 : ticket 288 1 17 4 10 20 4 35 49 [[6, 8, 4]] true := by
  exact certify 288 1 17 4 10 20 4 35 49 [[6, 8, 4]] true 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_8 : inRoll [1, 1, 0, 0] (Ways 288 1 17) := by
  exact receipt 288 1 17 [1, 1, 0, 0] rfl rfl rfl
theorem case_9 : ticket 1225 1 169 17 153 306 8 35 49 [[6, 8, 17]] true := by
  exact certify 1225 1 169 17 153 306 8 35 49 [[6, 8, 17]] true 25 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_9 : inRoll [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (Ways 1225 1 169) := by
  exact receipt 1225 1 169 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl rfl rfl
theorem case_10 : ticket 2449 1 600 34 595 1190 10 35 49 [[6, 8, 34]] true := by
  exact certify 2449 1 600 34 595 1190 10 35 49 [[6, 8, 34]] true 35 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_10 : inRoll [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] (Ways 2449 1 600) := by
  exact receipt 2449 1 600 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] rfl rfl rfl
theorem case_11 : ticket 2450 2 600 35 596 1192 10 204 288 [[35, 49, 1], [6, 8, 34]] true := by
  exact certify 2450 2 600 35 596 1192 10 204 288 [[35, 49, 1], [6, 8, 34]] true 36 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_11 : inRoll [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] (Ways 2450 2 600) := by
  exact receipt 2450 2 600 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] rfl rfl rfl
theorem case_12 : ticket 2500 2 1192 35 596 1192 10 204 288 [[35, 49, 1], [6, 8, 34]] true := by
  exact certify 2500 2 1192 35 596 1192 10 204 288 [[35, 49, 1], [6, 8, 34]] true 36 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem possible_12 : inRoll [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (Ways 2500 2 1192) := by
  exact receipt 2500 2 1192 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] rfl rfl rfl
theorem case_13 : ticket 2450 2 595 35 596 1192 10 204 288 [[35, 49, 1], [6, 8, 34]] false := by
  exact certify 2450 2 595 35 596 1192 10 204 288 [[35, 49, 1], [6, 8, 34]] false 36 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
