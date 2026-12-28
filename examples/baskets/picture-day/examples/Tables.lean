import PictureDay
open RunNames LineItems PictureDay
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def allTests : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | x+1, p => allTests x p && p x
theorem allTests_iff (n : Nat) (p : Nat → Bool) :
    allTests n p = true ↔ ∀ i,i<n → p i=true := by
  induction n with
  | zero => simp [allTests]
  | succ n ih =>
    rw [allTests,Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,l⟩ i hi => by
      by_cases e : i=n
      · exact e.symm ▸ l
      · exact h i (by omega),
      fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

theorem panelCheck (n : Nat) (a b s y : View)
    (h : allTests (n+1) (fun i => sameN (a i) (s i+y i))=true)
    (first : b 0=s 0)
    (t : allTests n (fun i => sameN (b (i+1)) (y i+s (i+1)))=true)
    (last : b (n+1)=y n) : Panel n a b s y := by
  unfold Panel allN implies both eqN addN successor zero
  refine ⟨fun i hi => of_decide_eq_true ((allTests_iff _ _).mp h i (Nat.lt_succ_of_le hi)),first,
          fun i hi => of_decide_eq_true ((allTests_iff _ _).mp t i hi),last⟩

theorem forcedCheck (n : Nat) (a b s y : View) (h : Panel n a b s y) :
    ∀ u v, Panel n a b u v → ∀ i,i≤n → u i=s i ∧ v i=y i :=
  fun _ _ g i hi => unique_law _ _ _ _ _ _ _ i g h hi

theorem randomCheck (n : Nat) (a b d : View) (flag : Bool)
    (r : allTests (n+1) (fun i => sameN (d i) (RandomDrop n b i))=true)
    (f : allTests (n+1) (fun i => sameN ((n+1)*a i) (RandomDrop n b i))=flag) :
    (∀ i,i≤n → d i=RandomDrop n b i) ∧ (Omit n a b ↔ flag=true) := by
  refine ⟨fun i hi => of_decide_eq_true ((allTests_iff _ _).mp r i (Nat.lt_succ_of_le hi)),?_⟩
  rw [← f,allTests_iff]
  exact ⟨fun p i hi => decide_eq_true (show (n+1)*a i=RandomDrop n b i from p i (Nat.le_of_lt_succ hi)),
    fun p i hi => show (n+1)*a i=RandomDrop n b i from of_decide_eq_true (p i (Nat.lt_succ_of_le hi))⟩

theorem spanCheck (a b s y : View) (l u : Nat) (h : Panel 2 a b s y)
    (lo : Spoke a b 0 + Silent a b 2=l) (hi : l+(Silent a b 1 + Spoke a b 1)=u) :
    ∀ k,Realizes a b k ↔ l≤k ∧ k≤u := by
  intro k
  have f : Fits two a b := necessary_law _ _ _ _ _ h
  refine Iff.trans (sharp_law _ _ k) (Iff.trans (and_iff_right f) ?_)
  change Spoke a b 0 + Silent a b 2 ≤ k ∧
    k ≤ Spoke a b 0 + Silent a b 2 + (Silent a b 1+Spoke a b 1) ↔ _
  rw [lo,hi]

theorem totalCheck (n : Nat) (a b : View) (x z : Nat)
    (ha : accMass a (n+1)=x) (hb : accMass b (n+2)=z) (hne : sameN x z=false) :
    ¬ Possible n a b ∧ accMass a (n+1)=x ∧ accMass b (n+2)=z := by
  refine ⟨fun h => ?_,ha,hb⟩
  have t : accMass a (n+1)=accMass b (n+2) := ((compatibility_law _ _ _).mp h).1
  unfold sameN at hne
  exact of_decide_eq_false hne (ha.symm.trans (t.trans hb))

theorem belowCheck (n : Nat) (a b : View) (i z : Nat) (ok : decide (i≤n)=true)
    (nz : decide (0<z)=true) (w : accMass a i=accMass b (i+1)+z) :
    ¬ Possible n a b ∧ accMass a i=accMass b (i+1)+z ∧ 0<z := by
  have h := of_decide_eq_true nz
  refine ⟨fun p => ?_,w,h⟩
  have l : accMass a i ≤ accMass b (i+1) :=
    (((compatibility_law _ _ _).mp p).2 i (show i≤n from of_decide_eq_true ok)).1
  omega

theorem aboveCheck (n : Nat) (a b : View) (i z : Nat) (ok : decide (i≤n)=true)
    (nz : decide (0<z)=true) (w : accMass b (i+1)=accMass a (i+1)+z) :
    ¬ Possible n a b ∧ accMass b (i+1)=accMass a (i+1)+z ∧ 0<z := by
  have h := of_decide_eq_true nz
  refine ⟨fun p => ?_,w,h⟩
  have l : accMass b (i+1) ≤ accMass a (i+1) :=
    (((compatibility_law _ _ _).mp p).2 i (show i≤n from of_decide_eq_true ok)).2
  omega
def oldRow0 (i : Nat) : Nat := [76, 72, 44][i]?.getD 0
def newRow0 (i : Nat) : Nat := [55, 63, 45, 29][i]?.getD 0
def quiet0 (i : Nat) : Nat := [55, 42, 15][i]?.getD 0
def said0 (i : Nat) : Nat := [21, 30, 29][i]?.getD 0
def drops0 (i : Nat) : Nat := [228, 216, 132][i]?.getD 0
theorem panel_0 : Panel 2 oldRow0 newRow0 quiet0 said0 := by
  exact panelCheck 2 oldRow0 newRow0 quiet0 said0 rfl rfl rfl rfl
theorem forced_0 : ∀ u v,Panel 2 oldRow0 newRow0 u v → ∀ i,i≤2 → u i=quiet0 i ∧ v i=said0 i := by
  exact forcedCheck 2 oldRow0 newRow0 quiet0 said0 panel_0
theorem random_0 : (∀ i,i≤2 → drops0 i=RandomDrop 2 newRow0 i) ∧ (Omit 2 oldRow0 newRow0 ↔ true=true) := by
  exact randomCheck 2 oldRow0 newRow0 drops0 true rfl rfl
theorem span_0 : ∀ k, Realizes oldRow0 newRow0 k ↔ 36≤k ∧ k≤108 := by
  exact spanCheck oldRow0 newRow0 quiet0 said0 36 108 panel_0 rfl rfl
def oldRow1 (i : Nat) : Nat := [76, 72, 44][i]?.getD 0
def newRow1 (i : Nat) : Nat := [76, 36, 36, 44][i]?.getD 0
def quiet1 (i : Nat) : Nat := [76, 36, 0][i]?.getD 0
def said1 (i : Nat) : Nat := [0, 36, 44][i]?.getD 0
def drops1 (i : Nat) : Nat := [264, 144, 168][i]?.getD 0
theorem panel_1 : Panel 2 oldRow1 newRow1 quiet1 said1 := by
  exact panelCheck 2 oldRow1 newRow1 quiet1 said1 rfl rfl rfl rfl
theorem forced_1 : ∀ u v,Panel 2 oldRow1 newRow1 u v → ∀ i,i≤2 → u i=quiet1 i ∧ v i=said1 i := by
  exact forcedCheck 2 oldRow1 newRow1 quiet1 said1 panel_1
theorem random_1 : (∀ i,i≤2 → drops1 i=RandomDrop 2 newRow1 i) ∧ (Omit 2 oldRow1 newRow1 ↔ false=true) := by
  exact randomCheck 2 oldRow1 newRow1 drops1 false rfl rfl
theorem span_1 : ∀ k, Realizes oldRow1 newRow1 k ↔ 0≤k ∧ k≤72 := by
  exact spanCheck oldRow1 newRow1 quiet1 said1 0 72 panel_1 rfl rfl
def oldRow2 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
def newRow2 (i : Nat) : Nat := [0, 0, 1, 0][i]?.getD 0
def quiet2 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def said2 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
def drops2 (i : Nat) : Nat := [0, 2, 1][i]?.getD 0
theorem panel_2 : Panel 2 oldRow2 newRow2 quiet2 said2 := by
  exact panelCheck 2 oldRow2 newRow2 quiet2 said2 rfl rfl rfl rfl
theorem forced_2 : ∀ u v,Panel 2 oldRow2 newRow2 u v → ∀ i,i≤2 → u i=quiet2 i ∧ v i=said2 i := by
  exact forcedCheck 2 oldRow2 newRow2 quiet2 said2 panel_2
theorem random_2 : (∀ i,i≤2 → drops2 i=RandomDrop 2 newRow2 i) ∧ (Omit 2 oldRow2 newRow2 ↔ false=true) := by
  exact randomCheck 2 oldRow2 newRow2 drops2 false rfl rfl
theorem span_2 : ∀ k, Realizes oldRow2 newRow2 k ↔ 0≤k ∧ k≤1 := by
  exact spanCheck oldRow2 newRow2 quiet2 said2 0 1 panel_2 rfl rfl
def oldRow3 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
def newRow3 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
def quiet3 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
def said3 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def drops3 (i : Nat) : Nat := [1, 2, 0][i]?.getD 0
theorem panel_3 : Panel 2 oldRow3 newRow3 quiet3 said3 := by
  exact panelCheck 2 oldRow3 newRow3 quiet3 said3 rfl rfl rfl rfl
theorem forced_3 : ∀ u v,Panel 2 oldRow3 newRow3 u v → ∀ i,i≤2 → u i=quiet3 i ∧ v i=said3 i := by
  exact forcedCheck 2 oldRow3 newRow3 quiet3 said3 panel_3
theorem random_3 : (∀ i,i≤2 → drops3 i=RandomDrop 2 newRow3 i) ∧ (Omit 2 oldRow3 newRow3 ↔ false=true) := by
  exact randomCheck 2 oldRow3 newRow3 drops3 false rfl rfl
theorem span_3 : ∀ k, Realizes oldRow3 newRow3 k ↔ 0≤k ∧ k≤1 := by
  exact spanCheck oldRow3 newRow3 quiet3 said3 0 1 panel_3 rfl rfl
def oldRow4 (i : Nat) : Nat := [76, 72, 44][i]?.getD 0
def newRow4 (i : Nat) : Nat := [77, 35, 36, 44][i]?.getD 0
theorem failed_4 : ¬ Possible 2 oldRow4 newRow4 ∧ accMass newRow4 1=accMass oldRow4 1+1 ∧ 0<1 := by
  exact aboveCheck 2 oldRow4 newRow4 0 1 rfl rfl rfl
def oldRow5 (i : Nat) : Nat := [76, 72, 44][i]?.getD 0
def newRow5 (i : Nat) : Nat := [55, 20, 88, 29][i]?.getD 0
theorem failed_5 : ¬ Possible 2 oldRow5 newRow5 ∧ accMass oldRow5 1=accMass newRow5 2+1 ∧ 0<1 := by
  exact belowCheck 2 oldRow5 newRow5 1 1 rfl rfl rfl
def oldRow6 (i : Nat) : Nat := [76, 72, 44][i]?.getD 0
def newRow6 (i : Nat) : Nat := [55, 63, 45, 28][i]?.getD 0
theorem failed_6 : ¬ Possible 2 oldRow6 newRow6 ∧ accMass oldRow6 3=192 ∧ accMass newRow6 4=191 := by
  exact totalCheck 2 oldRow6 newRow6 192 191 rfl rfl rfl
def oldRow7 (i : Nat) : Nat := [0][i]?.getD 0
def newRow7 (i : Nat) : Nat := [0, 0][i]?.getD 0
def quiet7 (i : Nat) : Nat := [0][i]?.getD 0
def said7 (i : Nat) : Nat := [0][i]?.getD 0
def drops7 (i : Nat) : Nat := [0][i]?.getD 0
theorem panel_7 : Panel 0 oldRow7 newRow7 quiet7 said7 := by
  exact panelCheck 0 oldRow7 newRow7 quiet7 said7 rfl rfl rfl rfl
theorem forced_7 : ∀ u v,Panel 0 oldRow7 newRow7 u v → ∀ i,i≤0 → u i=quiet7 i ∧ v i=said7 i := by
  exact forcedCheck 0 oldRow7 newRow7 quiet7 said7 panel_7
theorem random_7 : (∀ i,i≤0 → drops7 i=RandomDrop 0 newRow7 i) ∧ (Omit 0 oldRow7 newRow7 ↔ true=true) := by
  exact randomCheck 0 oldRow7 newRow7 drops7 true rfl rfl
def oldRow8 (i : Nat) : Nat := [13][i]?.getD 0
def newRow8 (i : Nat) : Nat := [5, 8][i]?.getD 0
def quiet8 (i : Nat) : Nat := [5][i]?.getD 0
def said8 (i : Nat) : Nat := [8][i]?.getD 0
def drops8 (i : Nat) : Nat := [13][i]?.getD 0
theorem panel_8 : Panel 0 oldRow8 newRow8 quiet8 said8 := by
  exact panelCheck 0 oldRow8 newRow8 quiet8 said8 rfl rfl rfl rfl
theorem forced_8 : ∀ u v,Panel 0 oldRow8 newRow8 u v → ∀ i,i≤0 → u i=quiet8 i ∧ v i=said8 i := by
  exact forcedCheck 0 oldRow8 newRow8 quiet8 said8 panel_8
theorem random_8 : (∀ i,i≤0 → drops8 i=RandomDrop 0 newRow8 i) ∧ (Omit 0 oldRow8 newRow8 ↔ true=true) := by
  exact randomCheck 0 oldRow8 newRow8 drops8 true rfl rfl
def oldRow9 (i : Nat) : Nat := [0, 0, 3][i]?.getD 0
def newRow9 (i : Nat) : Nat := [0, 0, 0, 3][i]?.getD 0
def quiet9 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def said9 (i : Nat) : Nat := [0, 0, 3][i]?.getD 0
def drops9 (i : Nat) : Nat := [0, 0, 9][i]?.getD 0
theorem panel_9 : Panel 2 oldRow9 newRow9 quiet9 said9 := by
  exact panelCheck 2 oldRow9 newRow9 quiet9 said9 rfl rfl rfl rfl
theorem forced_9 : ∀ u v,Panel 2 oldRow9 newRow9 u v → ∀ i,i≤2 → u i=quiet9 i ∧ v i=said9 i := by
  exact forcedCheck 2 oldRow9 newRow9 quiet9 said9 panel_9
theorem random_9 : (∀ i,i≤2 → drops9 i=RandomDrop 2 newRow9 i) ∧ (Omit 2 oldRow9 newRow9 ↔ true=true) := by
  exact randomCheck 2 oldRow9 newRow9 drops9 true rfl rfl
theorem span_9 : ∀ k, Realizes oldRow9 newRow9 k ↔ 0≤k ∧ k≤0 := by
  exact spanCheck oldRow9 newRow9 quiet9 said9 0 0 panel_9 rfl rfl
def oldRow10 (i : Nat) : Nat := [4, 0, 0][i]?.getD 0
def newRow10 (i : Nat) : Nat := [4, 0, 0, 0][i]?.getD 0
def quiet10 (i : Nat) : Nat := [4, 0, 0][i]?.getD 0
def said10 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def drops10 (i : Nat) : Nat := [12, 0, 0][i]?.getD 0
theorem panel_10 : Panel 2 oldRow10 newRow10 quiet10 said10 := by
  exact panelCheck 2 oldRow10 newRow10 quiet10 said10 rfl rfl rfl rfl
theorem forced_10 : ∀ u v,Panel 2 oldRow10 newRow10 u v → ∀ i,i≤2 → u i=quiet10 i ∧ v i=said10 i := by
  exact forcedCheck 2 oldRow10 newRow10 quiet10 said10 panel_10
theorem random_10 : (∀ i,i≤2 → drops10 i=RandomDrop 2 newRow10 i) ∧ (Omit 2 oldRow10 newRow10 ↔ true=true) := by
  exact randomCheck 2 oldRow10 newRow10 drops10 true rfl rfl
theorem span_10 : ∀ k, Realizes oldRow10 newRow10 k ↔ 0≤k ∧ k≤0 := by
  exact spanCheck oldRow10 newRow10 quiet10 said10 0 0 panel_10 rfl rfl
def oldRow11 (i : Nat) : Nat := [2, 1, 3, 2][i]?.getD 0
def newRow11 (i : Nat) : Nat := [1, 2, 1, 3, 1][i]?.getD 0
def quiet11 (i : Nat) : Nat := [1, 1, 1, 1][i]?.getD 0
def said11 (i : Nat) : Nat := [1, 0, 2, 1][i]?.getD 0
def drops11 (i : Nat) : Nat := [6, 8, 11, 7][i]?.getD 0
theorem panel_11 : Panel 3 oldRow11 newRow11 quiet11 said11 := by
  exact panelCheck 3 oldRow11 newRow11 quiet11 said11 rfl rfl rfl rfl
theorem forced_11 : ∀ u v,Panel 3 oldRow11 newRow11 u v → ∀ i,i≤3 → u i=quiet11 i ∧ v i=said11 i := by
  exact forcedCheck 3 oldRow11 newRow11 quiet11 said11 panel_11
theorem random_11 : (∀ i,i≤3 → drops11 i=RandomDrop 3 newRow11 i) ∧ (Omit 3 oldRow11 newRow11 ↔ false=true) := by
  exact randomCheck 3 oldRow11 newRow11 drops11 false rfl rfl
def oldRow12 (i : Nat) : Nat := [0, 4][i]?.getD 0
def newRow12 (i : Nat) : Nat := [1, 1, 2][i]?.getD 0
theorem failed_12 : ¬ Possible 1 oldRow12 newRow12 ∧ accMass newRow12 1=accMass oldRow12 1+1 ∧ 0<1 := by
  exact aboveCheck 1 oldRow12 newRow12 0 1 rfl rfl rfl
def oldRow13 (i : Nat) : Nat := [9, 1][i]?.getD 0
def newRow13 (i : Nat) : Nat := [4, 3, 3][i]?.getD 0
theorem failed_13 : ¬ Possible 1 oldRow13 newRow13 ∧ accMass oldRow13 1=accMass newRow13 2+2 ∧ 0<2 := by
  exact belowCheck 1 oldRow13 newRow13 1 2 rfl rfl rfl
def oldRow14 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
def newRow14 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
def quiet14 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def said14 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
def drops14 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 2304][i]?.getD 0
theorem panel_14 : Panel 8 oldRow14 newRow14 quiet14 said14 := by
  exact panelCheck 8 oldRow14 newRow14 quiet14 said14 rfl rfl rfl rfl
theorem forced_14 : ∀ u v,Panel 8 oldRow14 newRow14 u v → ∀ i,i≤8 → u i=quiet14 i ∧ v i=said14 i := by
  exact forcedCheck 8 oldRow14 newRow14 quiet14 said14 panel_14
theorem random_14 : (∀ i,i≤8 → drops14 i=RandomDrop 8 newRow14 i) ∧ (Omit 8 oldRow14 newRow14 ↔ true=true) := by
  exact randomCheck 8 oldRow14 newRow14 drops14 true rfl rfl
