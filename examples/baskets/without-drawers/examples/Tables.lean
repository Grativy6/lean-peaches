import BlindTables
open BlindTables
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def realize (r s : Row) := r.map (fun a => 2*(a-1)) ++ s.map (fun a => 2*a-1)
def promises (u v t r s : Row) (m n k : Nat) : Prop :=
  Explains r s u v ∧ timesAll r=m ∧ t.Perm (realize r s) ∧ Drawers r s=n ∧ n/2=k ∧
  Accept u v=true ∧ ∀ a b, Explains a b u v → a.Perm r ∧ b.Perm s

private theorem showYes (u v t r s : Row) (m n k : Nat)
    (c : Check r s u v=true) (q : timesAll r=m) (l : bagTest t (realize r s)=true)
    (d : Drawers r s=n) (h : n/2=k) : promises u v t r s m n k := by
  have e := (test_law r s u v).mp c
  exact ⟨e,q,(equality_law _ _).mp l,d,h,(exact_law _ _).mpr ⟨r,s,e⟩,
    fun a b f => only_law a b r s u v f e⟩

private theorem showNo (u v : Row) (h : Accept u v=false) : ¬ Possible u v :=
  (refuse_law _ _).mp h
def first0 : Row := [1, 1]
def second0 : Row := [4, 4, 4, 4, 4, 4]
def shape0 : Row := [2, 3, 3, 3]
def even0 : Row := [2]
def odd0 : Row := [2, 2, 2]
theorem case_0 : promises first0 second0 shape0 even0 odd0 2 11 5 := by
  exact showYes first0 second0 shape0 even0 odd0 2 11 5 rfl rfl rfl rfl rfl
def first1 : Row := [2, 2]
def second1 : Row := [8, 8, 8, 8, 8, 8]
theorem case_1 : ¬ Possible first1 second1 := by
  exact showNo first1 second1 rfl
def first2 : Row := []
def second2 : Row := [2, 2, 2, 2, 4, 4, 6, 6]
def shape2 : Row := [3, 3, 7]
def even2 : Row := []
def odd2 : Row := [2, 2, 4]
theorem case_2 : promises first2 second2 shape2 even2 odd2 1 13 6 := by
  exact showYes first2 second2 shape2 even2 odd2 1 13 6 rfl rfl rfl rfl rfl
def first3 : Row := []
def second3 : Row := [2, 2, 3, 3, 3, 3, 4, 4]
def shape3 : Row := [3, 5, 5]
def even3 : Row := []
def odd3 : Row := [2, 3, 3]
theorem case_3 : promises first3 second3 shape3 even3 odd3 1 13 6 := by
  exact showYes first3 second3 shape3 even3 odd3 1 13 6 rfl rfl rfl rfl rfl
def first4 : Row := [8, 8, 16, 16, 24, 24, 24, 24, 24, 24, 24, 24, 32, 32, 40, 40]
def second4 : Row := [96, 96, 96, 96, 96, 96]
def shape4 : Row := [2, 2, 2, 3, 3, 3, 10]
def even4 : Row := [2, 2, 2, 6]
def odd4 : Row := [2, 2, 2]
theorem case_4 : promises first4 second4 shape4 even4 odd4 48 25 12 := by
  exact showYes first4 second4 shape4 even4 odd4 48 25 12 rfl rfl rfl rfl rfl
def first5 : Row := [12, 12, 12, 12, 16, 16, 24, 24, 24, 24, 32, 32, 36, 36, 36, 36]
def second5 : Row := [96, 96, 96, 96, 96, 96]
def shape5 : Row := [3, 3, 3, 4, 6, 6]
def even5 : Row := [3, 4, 4]
def odd5 : Row := [2, 2, 2]
theorem case_5 : promises first5 second5 shape5 even5 odd5 48 25 12 := by
  exact showYes first5 second5 shape5 even5 odd5 48 25 12 rfl rfl rfl rfl rfl
def first6 : Row := []
def second6 : Row := [2, 2, 5, 5, 5, 5, 8, 8, 8, 8, 9, 9]
def shape6 : Row := [3, 9, 9]
def even6 : Row := []
def odd6 : Row := [2, 5, 5]
theorem case_6 : promises first6 second6 shape6 even6 odd6 1 21 10 := by
  exact showYes first6 second6 shape6 even6 odd6 1 21 10 rfl rfl rfl rfl rfl
def first7 : Row := []
def second7 : Row := [3, 3, 3, 3, 4, 4, 6, 6, 10, 10, 12, 12]
def shape7 : Row := [5, 5, 11]
def even7 : Row := []
def odd7 : Row := [3, 3, 6]
theorem case_7 : promises first7 second7 shape7 even7 odd7 1 21 10 := by
  exact showYes first7 second7 shape7 even7 odd7 1 21 10 rfl rfl rfl rfl rfl
def first8 : Row := [6, 4, 2, 4, 4, 2, 4, 6]
def second8 : Row := [16, 24, 32, 24, 24, 16, 32, 24]
def shape8 : Row := [2, 3, 5, 5, 6]
def even8 : Row := [2, 4]
def odd8 : Row := [2, 3, 3]
theorem case_8 : promises first8 second8 shape8 even8 odd8 8 21 10 := by
  exact showYes first8 second8 shape8 even8 odd8 8 21 10 rfl rfl rfl rfl rfl
def first9 : Row := [2, 2, 4, 4, 4, 4, 6, 6]
def second9 : Row := [16, 16, 16, 16, 16, 16]
def shape9 : Row := [2, 3, 3, 3, 6]
def even9 : Row := [2, 4]
def odd9 : Row := [2, 2, 2]
theorem case_9 : promises first9 second9 shape9 even9 odd9 8 17 8 := by
  exact showYes first9 second9 shape9 even9 odd9 8 17 8 rfl rfl rfl rfl rfl
def first10 : Row := [6, 4, 2, 4, 4, 2, 4, 6]
def second10 : Row := [16, 24, 16, 32, 24, 24, 16, 32, 24, 16]
theorem case_10 : ¬ Possible first10 second10 := by
  exact showNo first10 second10 rfl
def first11 : Row := []
def second11 : Row := [2, 2, 2, 2, 2]
theorem case_11 : ¬ Possible first11 second11 := by
  exact showNo first11 second11 rfl
def first12 : Row := []
def second12 : Row := [2, 2, 2, 2, 2, 2, 2, 2]
theorem case_12 : ¬ Possible first12 second12 := by
  exact showNo first12 second12 rfl
def first13 : Row := [2, 3]
def second13 : Row := [10, 10, 10, 10, 10, 10]
theorem case_13 : ¬ Possible first13 second13 := by
  exact showNo first13 second13 rfl
def first14 : Row := [1, 1, 1, 2]
def second14 : Row := [6, 6, 6, 6, 6, 6]
theorem case_14 : ¬ Possible first14 second14 := by
  exact showNo first14 second14 rfl
def first15 : Row := []
def second15 : Row := [17, 17]
theorem case_15 : ¬ Possible first15 second15 := by
  exact showNo first15 second15 rfl
def first16 : Row := []
def second16 : Row := []
theorem case_16 : ¬ Possible first16 second16 := by
  exact showNo first16 second16 rfl
