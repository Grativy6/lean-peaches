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
def archive0 : History := [[0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1, 1, 1], [1, 0, 0, 1, 0, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0]]
theorem case_0 : verdict 8 54 5 8 true true archive0 := by
  exact certify 8 54 5 8 true true archive0 rfl rfl rfl rfl
theorem cell_0_0 : exactCell 8 54 5 8 0 0 2 [0, 1, 1, 0, 2, 2, 2, 2] [[0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1]] := by
  exact receipt 8 54 5 8 0 0 2 [0, 1, 1, 0, 2, 2, 2, 2] [[0, 1, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0, 0, 1]] archive0 true true case_0 rfl rfl rfl rfl
theorem cell_0_1 : exactCell 8 54 5 8 1 0 5 [0, 2, 2, 1, 2, 2, 2, 2] [[0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 0, 0, 0, 0]] := by
  exact receipt 8 54 5 8 1 0 5 [0, 2, 2, 1, 2, 2, 2, 2] [[0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 0, 0, 0, 0]] archive0 true true case_0 rfl rfl rfl rfl
theorem cell_0_2 : exactCell 8 54 5 8 0 1 5 [1, 2, 2, 0, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0]] := by
  exact receipt 8 54 5 8 0 1 5 [1, 2, 2, 0, 2, 2, 2, 2] [[1, 0, 0, 0, 1, 1, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 0]] archive0 true true case_0 rfl rfl rfl rfl
theorem cell_0_3 : exactCell 8 54 5 8 1 1 2 [1, 0, 0, 1, 2, 2, 2, 2] [[1, 0, 0, 1, 0, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1]] := by
  exact receipt 8 54 5 8 1 1 2 [1, 0, 0, 1, 2, 2, 2, 2] [[1, 0, 0, 1, 0, 1, 1, 0], [1, 0, 0, 1, 1, 0, 0, 1]] archive0 true true case_0 rfl rfl rfl rfl
