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
def mail0 : Row := [16, 16, 16, 16, 16, 16]
def factors0 : Row := [2, 2, 2]
def odd0 : Row := [3, 3, 3]
theorem case_0 : ticket mail0 factors0 odd0 8 17 16 0 6 0 16 23 false := by
  exact showYes mail0 factors0 odd0 8 17 16 0 6 0 16 23 false rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail1 : Row := [16, 16, 16, 16, 16, 16]
def factors1 : Row := [2, 2, 2]
def odd1 : Row := [3, 3, 3]
theorem case_1 : ticket mail1 factors1 odd1 8 23 16 0 6 0 16 23 true := by
  exact showYes mail1 factors1 odd1 8 23 16 0 6 0 16 23 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail2 : Row := [4, 4, 4, 4, 4, 4, 22, 22, 22, 22, 40, 40, 40, 40, 54, 54, 54, 54, 64, 64, 64, 64, 70, 70, 70, 70, 72, 72]
def factors2 : Row := [2, 2, 2, 11, 11]
def odd2 : Row := [3, 3, 3, 21, 21]
theorem case_2 : ticket mail2 factors2 odd2 2 53 72 70 2 4 2 53 true := by
  exact showYes mail2 factors2 odd2 2 53 72 70 2 4 2 53 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail3 : Row := [6, 6, 6, 6, 10, 10, 10, 10, 12, 12, 12, 12, 16, 16, 30, 30, 42, 42, 52, 52, 60, 60, 66, 66, 70, 70, 72, 72]
def factors3 : Row := [6, 6, 16]
def odd3 : Row := [11, 11, 31]
theorem case_3 : ticket mail3 factors3 odd3 1 53 72 70 2 2 2 53 true := by
  exact showYes mail3 factors3 odd3 1 53 72 70 2 2 2 53 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail4 : Row := [16, 16, 88, 88, 88, 88, 160, 160, 160, 160, 216, 216, 216, 216, 256, 256, 256, 256, 280, 280, 280, 280, 288, 288]
def factors4 : Row := [2, 11, 11]
def odd4 : Row := [3, 21, 21]
theorem case_4 : ticket mail4 factors4 odd4 8 51 288 280 2 4 8 59 false := by
  exact showYes mail4 factors4 odd4 8 51 288 280 2 4 8 59 false rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail5 : Row := [16, 16, 16, 16, 24, 24, 24, 24, 64, 64, 120, 120, 168, 168, 208, 208, 240, 240, 264, 264, 280, 280, 288, 288]
def factors5 : Row := [4, 4, 16]
def odd5 : Row := [7, 7, 31]
theorem case_5 : ticket mail5 factors5 odd5 4 51 288 280 2 2 8 51 true := by
  exact showYes mail5 factors5 odd5 4 51 288 280 2 2 8 51 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail6 : Row := [2, 2, 3, 3, 4, 4, 4, 6, 6]
def factors6 : Row := [2, 3, 4]
def odd6 : Row := [3, 5, 7]
theorem case_6 : ticket mail6 factors6 odd6 1 14 6 4 2 3 1 15 false := by
  exact showYes mail6 factors6 odd6 1 14 6 4 2 3 1 15 false rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail7 : Row := [2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 8, 8, 9]
def factors7 : Row := [2, 2, 3, 4, 5]
def odd7 : Row := [3, 3, 5, 7, 9]
theorem case_7 : ticket mail7 factors7 odd7 1 30 9 8 1 2 1 27 true := by
  exact showYes mail7 factors7 odd7 1 30 9 8 1 2 1 27 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail8 : Row := [3, 3, 3, 3, 3, 3, 4, 4, 4]
def factors8 : Row := [3, 3, 3]
def odd8 : Row := [5, 5, 5]
theorem case_8 : ticket mail8 factors8 odd8 1 16 4 3 3 6 1 15 true := by
  exact showYes mail8 factors8 odd8 1 16 4 3 3 6 1 15 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail9 : Row := [2, 2, 2, 2, 2, 2]
def factors9 : Row := [2, 2, 2]
def odd9 : Row := [3, 3, 3]
theorem case_9 : ticket mail9 factors9 odd9 1 8 2 0 6 0 2 9 false := by
  exact showYes mail9 factors9 odd9 1 8 2 0 6 0 2 9 false rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail10 : Row := [32, 32, 32, 32, 32, 32]
def factors10 : Row := [2, 2, 2]
def odd10 : Row := [3, 3, 3]
theorem case_10 : ticket mail10 factors10 odd10 16 17 32 0 6 0 32 39 false := by
  exact showYes mail10 factors10 odd10 16 17 32 0 6 0 32 39 false rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail11 : Row := [8, 8, 8, 8, 8, 8]
def factors11 : Row := [2, 2, 2]
def odd11 : Row := [3, 3, 3]
theorem case_11 : ticket mail11 factors11 odd11 4 17 8 0 6 0 8 15 true := by
  exact showYes mail11 factors11 odd11 4 17 8 0 6 0 8 15 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail12 : Row := [4, 2, 6, 3, 4, 2, 3, 6, 4]
def factors12 : Row := [2, 3, 4]
def odd12 : Row := [3, 5, 7]
theorem case_12 : ticket mail12 factors12 odd12 1 18 6 4 2 3 1 15 true := by
  exact showYes mail12 factors12 odd12 1 18 6 4 2 3 1 15 true rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
def mail13 : Row := [16, 16, 16, 16, 16, 15]
theorem case_13 : ¬ Works mail13 := by
  exact showNo mail13 rfl
def mail14 : Row := [16, 16, 16, 16, 16]
theorem case_14 : ¬ Works mail14 := by
  exact showNo mail14 rfl
def mail15 : Row := [17, 17, 17, 17, 17, 17]
theorem case_15 : ¬ Works mail15 := by
  exact showNo mail15 rfl
def mail16 : Row := [16, 16, 16, 16, 16, 16, 16, 16]
theorem case_16 : ¬ Works mail16 := by
  exact showNo mail16 rfl
def mail17 : Row := []
theorem case_17 : ¬ Works mail17 := by
  exact showNo mail17 rfl
def mail18 : Row := [1, 2, 3, 4, 5, 6]
theorem case_18 : ¬ Works mail18 := by
  exact showNo mail18 rfl
