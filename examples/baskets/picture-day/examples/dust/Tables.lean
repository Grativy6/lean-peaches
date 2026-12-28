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
