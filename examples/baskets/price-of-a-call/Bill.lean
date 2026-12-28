import Edges
namespace Calls
open RunNames Parcel OneStep

def thirteen := 13
def fiftyFour := 54
def sixtyTwo := 62
def ninetyTwo := 92
def hundredFourteen := 114
def bill (n : Nat) (q : Panel) := total n q 0 43

def BillLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q =>
   implies (recorded reserve reserve fortyTwo n f)
    (implies (Detect fortyTwo fifteen fifteen n f q)
      (both (leN ninetyTwo (bill n q))
            (implies (leN n seven) (leN hundredFourteen (bill n q))))))))

def OneReadLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
   implies (Detect fortyTwo fifteen fifteen n f q)
     (implies (outside i) (implies (leN (cost n q i) one)
        (leN sixtyTwo (total n q fifteen thirteen))))))))

def TwoReadLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
   implies (Detect fortyTwo fifteen fifteen n f q)
     (implies (outside i) (implies (leN (cost n q i) two)
        (leN fiftyFour (total n q fifteen thirteen))))))))

def PortLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q =>
   implies (recorded reserve reserve fortyTwo n f)
     (implies (reliable reserve reserve fortyTwo n fourteen f q)
       (both (leN seven n) (both (leN ninetyTwo (bill n q))
           (implies (leN n seven) (leN hundredFourteen (bill n q)))))))))

theorem live {n i : Nat} {f q : Panel} (sep : Detect 42 15 15 n f q) (ex : outside i) :
    Apart n f q 15 13 i := by
  intro j l
  change j<13 at l
  have active : Band 42 15 15 (15+j) := by change 15≤15+j ∧ 15+j+15≤42;omega
  refine ⟨sep _ _ active ex.1 (show 15+j≠i by unfold outside at ex;omega),?_⟩
  intro k u e
  change k<13 at u
  change j≠k at e
  exact sep _ _ active (show 15+k≤42 by omega) (show 15+j≠15+k by omega)

theorem one_read_law : OneReadLaw := by
  intro n f q i sep ex cheap
  have h : 6*13+16≤total n q 15 13+32 := bonus_law n f q 15 13 i 5 1 (live sep ex) cheap
    (show 1≤5 by decide)
  change 62 ≤ total n q 15 13
  omega

theorem two_read_law : TwoReadLaw := by
  intro n f q i sep ex cheap
  have h : 6*13+8≤total n q 15 13+32 := bonus_law n f q 15 13 i 5 2 (live sep ex) cheap
    (show 2≤5 by decide)
  change 54 ≤ total n q 15 13
  omega

theorem floor_cost (n : Nat) (q : Panel) (a r k : Nat) (h : ∀ i, a≤i → i<a+r → k≤cost n q i) :
    k*r ≤ total n q a r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [Nat.mul_succ,total]
    exact Nat.add_le_add (ih (fun i l u => h i l (by omega))) (h _ (by omega) (by omega))

theorem cut_sum (n : Nat) (q : Panel) (a b r : Nat) :
    total n q a (b+r) = total n q a b + total n q (a+b) r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [Nat.add_succ,total,ih,total,Nat.add_assoc a b r,Nat.add_assoc]

theorem outside_total {n k : Nat} {q : Panel} (h : ∀ i, outside i → k≤cost n q i) :
    total n q 15 13 + 30*k ≤ bill n q := by
  have x := floor_cost n q 0 15 k (fun i _ u => h i (by unfold outside;omega))
  have y := floor_cost n q 28 15 k (fun i l u => h i (by unfold outside;omega))
  have w : bill n q = total n q 0 15 + (total n q 15 13 + total n q 28 15) := by
    exact (cut_sum n q 0 15 (13+15)).trans (congrArg (total n q 0 15 + ·) (cut_sum n q 15 13 15))
  omega

theorem bill_law : BillLaw := by
  intro n f q actual sep
  change 92≤bill n q ∧ (n≤7 → 114≤bill n q)
  have l : 5*13≤total n q 15 13+16 :=
    charge_law n f q 15 13 0 4 (live sep (by unfold outside;omega))
  have base := outside_total (n:=n) (q:=q) (k:=1) (fun i e => outside_law n f q i actual sep e)
  by_cases a : total n q 15 13 < 54
  · have z : total n q 15 13+30*3 ≤ bill n q := by
      apply outside_total
      intro i e
      by_cases w : cost n q i ≤ 2
      · have b : 54 ≤ total n q 15 13 := two_read_law n f q i sep e w
        omega
      · omega
    omega
  · by_cases b : total n q 15 13 < 62
    · have z : total n q 15 13+30*2 ≤ bill n q := by
        apply outside_total
        intro i e
        by_cases w : cost n q i ≤ 1
        · have eq : 62 ≤ total n q 15 13 := one_read_law n f q i sep e w
          omega
        · omega
      omega
    · refine ⟨by omega,?_⟩
      intro few
      have z := outside_total (n:=n) (q:=q) (k:=2)
        (fun i e => second_law n f q i actual sep few e)
      omega

theorem port_law : PortLaw := by
  intro n f q actual guarantee
  have d := (miss_law _ _ _ _ _ fixed_law fixed_law 42 n f q actual).mp guarantee
  exact ⟨ceiling_law n f q actual d,bill_law n f q actual d⟩
end Calls
