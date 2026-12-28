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
def first0 : Row := [8, 8, 16, 16, 24, 24, 24, 24, 24, 24, 24, 24, 32, 32, 40, 40]
def second0 : Row := [96, 96, 96, 96, 96, 96]
def shape0 : Row := [2, 2, 2, 3, 3, 3, 10]
def even0 : Row := [2, 2, 2, 6]
def odd0 : Row := [2, 2, 2]
theorem case_0 : promises first0 second0 shape0 even0 odd0 48 25 12 := by
  exact showYes first0 second0 shape0 even0 odd0 48 25 12 rfl rfl rfl rfl rfl
