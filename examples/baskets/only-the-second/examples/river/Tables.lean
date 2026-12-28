import SecondPeak
open BlindTables SecondPeak
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def ticket (v s odds : Row) (m stock h j top second g cap : Nat) (ready : Bool) : Prop :=
    Works v ∧ high v=h ∧ below v h=j ∧ hits v h=top ∧ hits v j=second ∧ divisor v=g ∧
    ReadScale v=m ∧ GridRead v=m ∧
    Origin (Partner m) s v ∧ (Factors v).Perm s ∧ s.map (fun a=>2*a-1)=odds ∧
    Quote v=cap ∧ (Serves v stock ↔ ready=true)

private theorem showYes (v s odds : Row) (m stock h j top second g cap : Nat) (ready : Bool)
    (sc : timesAll (Partner m)=m)
    (len : (longEnough (Partner m) && longEnough s) = true)
    (side : (atLeast s.length 3 && oddN s.length) = true)
    (env : bagTest v (Sheet true m s)=true)
    (hi : high v=h) (mid : below v h=j) (a : hits v h=top) (b : hits v j=second)
    (grid : divisor v=g) (raw : s.map (fun x=>2*x-1)=odds)
    (d : Drawers (Partner m) s=cap) (k : atLeast 1 (total (Partner m))=true)
    (report : atLeast stock cap=ready) :
    ticket v s odds m stock h j top second g cap ready := by
  simp only [longEnough,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at len
  simp only [atLeast,Bool.and_eq_true,decide_eq_true_eq] at side k
  have o : Origin (Partner m) s v := by
    refine ⟨⟨len.1,len.2,side⟩,?_⟩
    rw [sc]
    exact (equality_law _ _).mp env
  have w : Works v := ⟨_,_,o⟩
  have p : (Factors v).Perm s := List.Perm.symm (necessity_law _ _ _ o).2
  have q : Quote v=cap := Eq.trans (Eq.symm ((floor_law _ _ _ o).2.mpr k)) d
  have r : ReadScale v=m := Eq.trans (Eq.symm (necessity_law _ _ _ o).1) sc
  have e : GridRead v=m := by
    have f : Admits (timesAll (Partner m)) s v :=
      ⟨(width_law _ _ o.1).2,show 0<s.length by omega,o.2⟩
    exact Eq.trans (second_law _ _ _ f) sc
  refine ⟨w,hi,mid,a,b,grid,r,e,o,p,raw,q,?_⟩
  rw [show Serves v stock ↔ Quote v≤stock from budget_law _ _ w,q,← report]
  exact (decide_eq_true_iff).symm

private theorem showNo (v : Row) (h : Confirm v=false) : ¬Works v :=
  (no_law _).mp h
def mail0 : Row := [16, 16, 88, 88, 88, 88, 160, 160, 160, 160, 216, 216, 216, 216, 256, 256, 256, 256, 280, 280, 280, 280, 288, 288]
def factors0 : Row := [2, 11, 11]
def odd0 : Row := [3, 21, 21]
theorem case_0 : ticket mail0 factors0 odd0 8 51 288 280 2 4 8 59 false := by
  exact showYes mail0 factors0 odd0 8 51 288 280 2 4 8 59 false rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
