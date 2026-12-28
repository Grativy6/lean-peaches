import TwoAtTheTill
open RunNames BlindTables CallSheet TwoAtTheTill
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

def indexRows (k t : Nat) : History :=
  (history k).filter (fun s=>decide (assess (ladder k) s=t))

def code (v : History) (i : Nat) :=
  if v.all (visible i 0) then 0 else if v.all (visible i 1) then 1 else 2
def mask (k : Nat) (v : History) : Row :=
  if v.isEmpty then [] else (ladder k).map (code v)
def verdict (k t a b : Nat) (oneOK twoOK : Bool) (hist : History) :=
  Names k a b ∧
  (oneOK=true ↔ ∃ x,t=triangle k+x ∧ OneOpen k x) ∧
  (twoOK=true ↔ ∃ x,t=triangle k+x ∧ TwoOpen k x) ∧
  hist=indexRows k t

def exactCell (k t a b p q cnt : Nat) (pattern : Row) (rows : History) :=
  Names k a b ∧ p≤1 ∧ q≤1 ∧ rows.Nodup ∧ rows.length=cnt ∧ mask k rows=pattern ∧
  ∀ s, s∈rows ↔ (s∈history k ∧ assess (ladder k) s=t ∧
    visible a p s=true ∧ visible b q s=true)

private theorem certify (k t a b : Nat) (oneOK twoOK : Bool) (h : History)
    (n : decide (0<a ∧ a<b ∧ b≤k)=true)
    (x : Solo k t=oneOK) (y : Duo k t=twoOK)
    (e : indexRows k t=h) : verdict k t a b oneOK twoOK h := by
  have f := of_decide_eq_true n
  have d : 2≤k := by omega
  subst oneOK;subst twoOK
  have v := buyer_law _ t d
  exact ⟨f,v.1,v.2,e.symm⟩

private theorem receipt (k t a b p q cnt : Nat) (pattern : Row) (rows h : History)
    (oneOK twoOK : Bool) (ok : verdict k t a b oneOK twoOK h)
    (fp : decide (p≤1 ∧ q≤1)=true)
    (eq : h.filter (Mark a b p q)=rows)
    (numberOK : rows.length=cnt) (seen : mask k rows=pattern) :
    exactCell k t a b p q cnt pattern rows := by
  have f := of_decide_eq_true fp
  refine ⟨ok.1,f.1,f.2,?_,numberOK,seen,?_⟩
  · rw [←eq,ok.2.2.2]
    exact List.Pairwise.filter _ (List.Pairwise.filter _ (show (history k).Nodup from (list_law k).1))
  · intro s
    rw [←eq,ok.2.2.2]
    unfold indexRows Mark andB
    simp only [List.mem_filter,decide_eq_true_eq,Bool.and_eq_true,and_assoc]
def archive0 : History := [[0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1]]
theorem case_0 : verdict 7 42 6 7 true true archive0 := by
  exact certify 7 42 6 7 true true archive0 rfl rfl rfl rfl
theorem cell_0_0 : exactCell 7 42 6 7 0 0 1 [0, 0, 1, 1, 1, 1, 0] [[0, 0, 1, 1, 1, 1, 0]] := by
  exact receipt 7 42 6 7 0 0 1 [0, 0, 1, 1, 1, 1, 0] [[0, 0, 1, 1, 1, 1, 0]] archive0 true true case_0 rfl rfl rfl rfl
theorem cell_0_1 : exactCell 7 42 6 7 1 0 3 [0, 1, 2, 2, 2, 2, 2] [[0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0]] := by
  exact receipt 7 42 6 7 1 0 3 [0, 1, 2, 2, 2, 2, 2] [[0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0]] archive0 true true case_0 rfl rfl rfl rfl
theorem cell_0_2 : exactCell 7 42 6 7 0 1 3 [1, 0, 2, 2, 2, 2, 2] [[1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0]] := by
  exact receipt 7 42 6 7 0 1 3 [1, 0, 2, 2, 2, 2, 2] [[1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0]] archive0 true true case_0 rfl rfl rfl rfl
theorem cell_0_3 : exactCell 7 42 6 7 1 1 1 [1, 1, 0, 0, 0, 0, 1] [[1, 1, 0, 0, 0, 0, 1]] := by
  exact receipt 7 42 6 7 1 1 1 [1, 1, 0, 0, 0, 0, 1] [[1, 1, 0, 0, 0, 0, 1]] archive0 true true case_0 rfl rfl rfl rfl
def archive1 : History := [[0, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0, 1]]
theorem case_1 : verdict 7 42 1 2 true true archive1 := by
  exact certify 7 42 1 2 true true archive1 rfl rfl rfl rfl
theorem cell_1_0 : exactCell 7 42 1 2 0 0 2 [2, 2, 2, 2, 1, 0, 0] [[0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 1, 0, 0]] := by
  exact receipt 7 42 1 2 0 0 2 [2, 2, 2, 2, 1, 0, 0] [[0, 1, 1, 0, 1, 0, 0], [1, 0, 0, 1, 1, 0, 0]] archive1 true true case_1 rfl rfl rfl rfl
theorem cell_1_1 : exactCell 7 42 1 2 1 0 2 [2, 1, 0, 2, 2, 0, 1] [[0, 1, 0, 1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1]] := by
  exact receipt 7 42 1 2 1 0 2 [2, 1, 0, 2, 2, 0, 1] [[0, 1, 0, 1, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1]] archive1 true true case_1 rfl rfl rfl rfl
theorem cell_1_2 : exactCell 7 42 1 2 0 1 2 [2, 0, 1, 2, 2, 1, 0] [[0, 0, 1, 1, 1, 1, 0], [1, 0, 1, 0, 0, 1, 0]] := by
  exact receipt 7 42 1 2 0 1 2 [2, 0, 1, 2, 2, 1, 0] [[0, 0, 1, 1, 1, 1, 0], [1, 0, 1, 0, 0, 1, 0]] archive1 true true case_1 rfl rfl rfl rfl
theorem cell_1_3 : exactCell 7 42 1 2 1 1 2 [2, 2, 2, 2, 0, 1, 1] [[0, 1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 1, 1]] := by
  exact receipt 7 42 1 2 1 1 2 [2, 2, 2, 2, 0, 1, 1] [[0, 1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 1, 1]] archive1 true true case_1 rfl rfl rfl rfl
def archive2 : History := [[0, 0, 1, 1, 1, 0, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 1, 0], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 0, 1, 0], [1, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 0]]
theorem case_2 : verdict 7 41 5 7 true true archive2 := by
  exact certify 7 41 5 7 true true archive2 rfl rfl rfl rfl
theorem cell_2_0 : exactCell 7 41 5 7 0 0 2 [0, 1, 0, 1, 2, 2, 2] [[0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 0]] := by
  exact receipt 7 41 5 7 0 0 2 [0, 1, 0, 1, 2, 2, 2] [[0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 0]] archive2 true true case_2 rfl rfl rfl rfl
theorem cell_2_1 : exactCell 7 41 5 7 1 0 2 [0, 2, 1, 2, 2, 2, 2] [[0, 0, 1, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 0]] := by
  exact receipt 7 41 5 7 1 0 2 [0, 2, 1, 2, 2, 2, 2] [[0, 0, 1, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 0]] archive2 true true case_2 rfl rfl rfl rfl
theorem cell_2_2 : exactCell 7 41 5 7 0 1 3 [1, 2, 0, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 0, 1, 0], [1, 1, 0, 0, 0, 0, 0]] := by
  exact receipt 7 41 5 7 0 1 3 [1, 2, 0, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 0, 1, 0], [1, 1, 0, 0, 0, 0, 0]] archive2 true true case_2 rfl rfl rfl rfl
theorem cell_2_3 : exactCell 7 41 5 7 1 1 1 [1, 0, 1, 0, 0, 0, 1] [[1, 0, 1, 0, 0, 0, 1]] := by
  exact receipt 7 41 5 7 1 1 1 [1, 0, 1, 0, 0, 0, 1] [[1, 0, 1, 0, 0, 0, 1]] archive2 true true case_2 rfl rfl rfl rfl
def archive3 : History := [[0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 0], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 1, 0, 0, 0], [1, 0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0], [1, 1, 0, 0, 0, 1, 0]]
theorem case_3 : verdict 7 43 4 6 true true archive3 := by
  exact certify 7 43 4 6 true true archive3 rfl rfl rfl rfl
theorem cell_3_0 : exactCell 7 43 4 6 0 0 2 [1, 0, 1, 0, 2, 2, 2] [[1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0]] := by
  exact receipt 7 43 4 6 0 0 2 [1, 0, 1, 0, 2, 2, 2] [[1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0]] archive3 true true case_3 rfl rfl rfl rfl
theorem cell_3_1 : exactCell 7 43 4 6 1 0 2 [2, 0, 2, 1, 1, 2, 1] [[0, 0, 1, 1, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1]] := by
  exact receipt 7 43 4 6 1 0 2 [2, 0, 2, 1, 1, 2, 1] [[0, 0, 1, 1, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1]] archive3 true true case_3 rfl rfl rfl rfl
theorem cell_3_2 : exactCell 7 43 4 6 0 1 2 [2, 1, 2, 0, 2, 2, 2] [[0, 1, 1, 0, 1, 0, 1], [1, 1, 0, 0, 0, 1, 0]] := by
  exact receipt 7 43 4 6 0 1 2 [2, 1, 2, 0, 2, 2, 2] [[0, 1, 1, 0, 1, 0, 1], [1, 1, 0, 0, 0, 1, 0]] archive3 true true case_3 rfl rfl rfl rfl
theorem cell_3_3 : exactCell 7 43 4 6 1 1 2 [0, 1, 2, 1, 2, 2, 0] [[0, 1, 0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 0, 0]] := by
  exact receipt 7 43 4 6 1 1 2 [0, 1, 2, 1, 2, 2, 0] [[0, 1, 0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 0, 0]] archive3 true true case_3 rfl rfl rfl rfl
def archive4 : History := [[0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 0, 1], [1, 0, 0, 0, 1, 1, 0], [1, 0, 0, 1, 0, 0, 1], [1, 0, 1, 0, 0, 0, 0]]
theorem case_4 : verdict 7 40 6 7 true false archive4 := by
  exact certify 7 40 6 7 true false archive4 rfl rfl rfl rfl
theorem cell_4_0 : exactCell 7 40 6 7 0 0 2 [0, 0, 1, 1, 2, 2, 2] [[0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0]] := by
  exact receipt 7 40 6 7 0 0 2 [0, 0, 1, 1, 2, 2, 2] [[0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0]] archive4 true false case_4 rfl rfl rfl rfl
theorem cell_4_1 : exactCell 7 40 6 7 1 0 3 [0, 1, 2, 2, 2, 2, 2] [[0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 0, 1]] := by
  exact receipt 7 40 6 7 1 0 3 [0, 1, 2, 2, 2, 2, 2] [[0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 0, 1]] archive4 true false case_4 rfl rfl rfl rfl
theorem cell_4_2 : exactCell 7 40 6 7 0 1 3 [1, 0, 2, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 0], [1, 0, 0, 1, 0, 0, 1], [1, 0, 1, 0, 0, 0, 0]] := by
  exact receipt 7 40 6 7 0 1 3 [1, 0, 2, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 0], [1, 0, 0, 1, 0, 0, 1], [1, 0, 1, 0, 0, 0, 0]] archive4 true false case_4 rfl rfl rfl rfl
theorem cell_4_3 : exactCell 7 40 6 7 1 1 0 [] [] := by
  exact receipt 7 40 6 7 1 1 0 [] [] archive4 true false case_4 rfl rfl rfl rfl
def archive5 : History := [[0, 1, 0, 1], [1, 0, 0, 0]]
theorem case_5 : verdict 4 14 2 4 false false archive5 := by
  exact certify 4 14 2 4 false false archive5 rfl rfl rfl rfl
theorem cell_5_0 : exactCell 4 14 2 4 0 0 1 [0, 1, 0, 1] [[0, 1, 0, 1]] := by
  exact receipt 4 14 2 4 0 0 1 [0, 1, 0, 1] [[0, 1, 0, 1]] archive5 false false case_5 rfl rfl rfl rfl
theorem cell_5_1 : exactCell 4 14 2 4 1 0 0 [] [] := by
  exact receipt 4 14 2 4 1 0 0 [] [] archive5 false false case_5 rfl rfl rfl rfl
theorem cell_5_2 : exactCell 4 14 2 4 0 1 1 [1, 0, 0, 0] [[1, 0, 0, 0]] := by
  exact receipt 4 14 2 4 0 1 1 [1, 0, 0, 0] [[1, 0, 0, 0]] archive5 false false case_5 rfl rfl rfl rfl
theorem cell_5_3 : exactCell 4 14 2 4 1 1 0 [] [] := by
  exact receipt 4 14 2 4 1 1 0 [] [] archive5 false false case_5 rfl rfl rfl rfl
def archive6 : History := [[0, 1, 1, 0], [1, 0, 0, 1]]
theorem case_6 : verdict 4 15 2 4 true false archive6 := by
  exact certify 4 15 2 4 true false archive6 rfl rfl rfl rfl
theorem cell_6_0 : exactCell 4 15 2 4 0 0 0 [] [] := by
  exact receipt 4 15 2 4 0 0 0 [] [] archive6 true false case_6 rfl rfl rfl rfl
theorem cell_6_1 : exactCell 4 15 2 4 1 0 1 [0, 1, 1, 0] [[0, 1, 1, 0]] := by
  exact receipt 4 15 2 4 1 0 1 [0, 1, 1, 0] [[0, 1, 1, 0]] archive6 true false case_6 rfl rfl rfl rfl
theorem cell_6_2 : exactCell 4 15 2 4 0 1 1 [1, 0, 0, 1] [[1, 0, 0, 1]] := by
  exact receipt 4 15 2 4 0 1 1 [1, 0, 0, 1] [[1, 0, 0, 1]] archive6 true false case_6 rfl rfl rfl rfl
theorem cell_6_3 : exactCell 4 15 2 4 1 1 0 [] [] := by
  exact receipt 4 15 2 4 1 1 0 [] [] archive6 true false case_6 rfl rfl rfl rfl
def archive7 : History := [[0, 1, 1], [1, 0, 0]]
theorem case_7 : verdict 3 9 1 3 true false archive7 := by
  exact certify 3 9 1 3 true false archive7 rfl rfl rfl rfl
theorem cell_7_0 : exactCell 3 9 1 3 0 0 0 [] [] := by
  exact receipt 3 9 1 3 0 0 0 [] [] archive7 true false case_7 rfl rfl rfl rfl
theorem cell_7_1 : exactCell 3 9 1 3 1 0 1 [0, 1, 1] [[0, 1, 1]] := by
  exact receipt 3 9 1 3 1 0 1 [0, 1, 1] [[0, 1, 1]] archive7 true false case_7 rfl rfl rfl rfl
theorem cell_7_2 : exactCell 3 9 1 3 0 1 1 [1, 0, 0] [[1, 0, 0]] := by
  exact receipt 3 9 1 3 0 1 1 [1, 0, 0] [[1, 0, 0]] archive7 true false case_7 rfl rfl rfl rfl
theorem cell_7_3 : exactCell 3 9 1 3 1 1 0 [] [] := by
  exact receipt 3 9 1 3 1 1 0 [] [] archive7 true false case_7 rfl rfl rfl rfl
def archive8 : History := [[0, 1]]
theorem case_8 : verdict 2 4 1 2 false false archive8 := by
  exact certify 2 4 1 2 false false archive8 rfl rfl rfl rfl
theorem cell_8_0 : exactCell 2 4 1 2 0 0 0 [] [] := by
  exact receipt 2 4 1 2 0 0 0 [] [] archive8 false false case_8 rfl rfl rfl rfl
theorem cell_8_1 : exactCell 2 4 1 2 1 0 1 [0, 1] [[0, 1]] := by
  exact receipt 2 4 1 2 1 0 1 [0, 1] [[0, 1]] archive8 false false case_8 rfl rfl rfl rfl
theorem cell_8_2 : exactCell 2 4 1 2 0 1 0 [] [] := by
  exact receipt 2 4 1 2 0 1 0 [] [] archive8 false false case_8 rfl rfl rfl rfl
theorem cell_8_3 : exactCell 2 4 1 2 1 1 0 [] [] := by
  exact receipt 2 4 1 2 1 1 0 [] [] archive8 false false case_8 rfl rfl rfl rfl
def archive9 : History := [[0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1, 1, 1], [1, 0, 0, 1, 0, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0]]
theorem case_9 : verdict 8 54 5 8 true true archive9 := by
  exact certify 8 54 5 8 true true archive9 rfl rfl rfl rfl
theorem cell_9_0 : exactCell 8 54 5 8 0 0 2 [0, 1, 1, 0, 2, 2, 2, 2] [[0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1]] := by
  exact receipt 8 54 5 8 0 0 2 [0, 1, 1, 0, 2, 2, 2, 2] [[0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1]] archive9 true true case_9 rfl rfl rfl rfl
theorem cell_9_1 : exactCell 8 54 5 8 1 0 5 [0, 2, 2, 1, 2, 2, 2, 2] [[0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 0, 0, 0, 0]] := by
  exact receipt 8 54 5 8 1 0 5 [0, 2, 2, 1, 2, 2, 2, 2] [[0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 0, 0, 0, 0]] archive9 true true case_9 rfl rfl rfl rfl
theorem cell_9_2 : exactCell 8 54 5 8 0 1 5 [1, 2, 2, 0, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0]] := by
  exact receipt 8 54 5 8 0 1 5 [1, 2, 2, 0, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0]] archive9 true true case_9 rfl rfl rfl rfl
theorem cell_9_3 : exactCell 8 54 5 8 1 1 2 [1, 0, 0, 1, 2, 2, 2, 2] [[1, 0, 0, 1, 0, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1]] := by
  exact receipt 8 54 5 8 1 1 2 [1, 0, 0, 1, 2, 2, 2, 2] [[1, 0, 0, 1, 0, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1]] archive9 true true case_9 rfl rfl rfl rfl
def archive10 : History := []
theorem case_10 : verdict 7 57 1 2 false false archive10 := by
  exact certify 7 57 1 2 false false archive10 rfl rfl rfl rfl
theorem cell_10_0 : exactCell 7 57 1 2 0 0 0 [] [] := by
  exact receipt 7 57 1 2 0 0 0 [] [] archive10 false false case_10 rfl rfl rfl rfl
theorem cell_10_1 : exactCell 7 57 1 2 1 0 0 [] [] := by
  exact receipt 7 57 1 2 1 0 0 [] [] archive10 false false case_10 rfl rfl rfl rfl
theorem cell_10_2 : exactCell 7 57 1 2 0 1 0 [] [] := by
  exact receipt 7 57 1 2 0 1 0 [] [] archive10 false false case_10 rfl rfl rfl rfl
theorem cell_10_3 : exactCell 7 57 1 2 1 1 0 [] [] := by
  exact receipt 7 57 1 2 1 1 0 [] [] archive10 false false case_10 rfl rfl rfl rfl
def archive11 : History := [[0, 0, 0, 0, 0, 0, 0]]
theorem case_11 : verdict 7 28 1 6 false false archive11 := by
  exact certify 7 28 1 6 false false archive11 rfl rfl rfl rfl
theorem cell_11_0 : exactCell 7 28 1 6 0 0 1 [0, 0, 0, 0, 0, 0, 0] [[0, 0, 0, 0, 0, 0, 0]] := by
  exact receipt 7 28 1 6 0 0 1 [0, 0, 0, 0, 0, 0, 0] [[0, 0, 0, 0, 0, 0, 0]] archive11 false false case_11 rfl rfl rfl rfl
theorem cell_11_1 : exactCell 7 28 1 6 1 0 0 [] [] := by
  exact receipt 7 28 1 6 1 0 0 [] [] archive11 false false case_11 rfl rfl rfl rfl
theorem cell_11_2 : exactCell 7 28 1 6 0 1 0 [] [] := by
  exact receipt 7 28 1 6 0 1 0 [] [] archive11 false false case_11 rfl rfl rfl rfl
theorem cell_11_3 : exactCell 7 28 1 6 1 1 0 [] [] := by
  exact receipt 7 28 1 6 1 1 0 [] [] archive11 false false case_11 rfl rfl rfl rfl
