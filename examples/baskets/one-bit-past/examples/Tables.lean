import OnePast
open RunNames LineItems OnePast
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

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

theorem positiveCheck (c : View) (n : Nat)
    (q : allTests n (fun i => decide (0<c i))=true) :
    LiveGroups n c := by
  intro i hi
  exact show 0<c i from of_decide_eq_true ((allTests_iff _ _).mp q i hi)

def Early (s : Nat) (w : Matrix) : Matrix := fun i x => w i x/s
def Late (s : Nat) (w : Matrix) : Matrix := fun i x => w i x%s

theorem boundCheck (n b k h s : Nat) (c : View) (d l : Nat) (needs risks : View)
    (p : LiveGroups n c) (kb : decide (k≤b)=true)
    (size : power k=h) (span : power (b-k)=s)
    (dem : Demand n s c=d) (floorValue : Floor n s c=l)
    (dn : allTests n (fun i => sameN (Need s (c i)) (needs i))=true)
    (ls : allTests n (fun i => sameN (Loss s (c i)) (risks i))=true) :
    power k=h ∧ power (b-k)=s ∧ Demand n s c=d ∧ Floor n s c=l ∧
    (∀ i,i<n → Need s (c i)=needs i ∧ Loss s (c i)=risks i) ∧
    (Binary n b k c ↔ d≤h) ∧
    (∀ u v,Letters n h s c u v → l≤Seen n c u) := by
  have hs : 0<s := by rw [← span]; exact Nat.pow_pos (by decide : 2>0)
  refine ⟨size,span,dem,floorValue,?_,?_,?_⟩
  · intro i hi
    exact ⟨of_decide_eq_true ((allTests_iff _ _).mp dn i hi),of_decide_eq_true ((allTests_iff _ _).mp ls i hi)⟩
  · change k≤b ∧ Possible n (power k) (power (b-k)) c ↔ d≤h
    rw [size,span,and_iff_right (of_decide_eq_true kb)]
    have v : Possible n h s c ↔ LiveGroups n c ∧ Demand n s c≤h := exact_law _ _ _ _ hs
    rw [v,and_iff_right p,dem]
  · intro u v r
    rw [← floorValue]
    exact (unavoidable_law _ _ _ _ _ _ hs r).1

theorem packingCheck (n h s : Nat) (c : View) (d l : Nat) (p : LiveGroups n c)
    (hs : decide (0<s)=true) (dem : Demand n s c=d) (low : Floor n s c=l)
    (enough : decide (d≤h)=true) :
    Letters n h s c (Give s c) (Keep s) ∧ Seen n c (Give s c)=l ∧
    Heads n h (Packed s c)=d := by
  have pos := of_decide_eq_true hs
  have a : Demand n s c≤h := by rw [dem];exact of_decide_eq_true enough
  obtain ⟨r,t⟩ := write_law _ _ _ _ pos p a
  exact ⟨r,Eq.trans t low,Eq.trans (construction_law _ _ _ _ pos p a).2.1 dem⟩

theorem overCheck (n h s : Nat) (c : View)
    (hs : decide (0<s)=true) (over : decide (h<Demand n s c)=true) :
    ¬ (∃ u v,Letters n h s c u v) := by
  intro code
  have pos := of_decide_eq_true hs
  have p := (width_law n h s c pos).mpr code
  exact Nat.not_le_of_lt (of_decide_eq_true over) ((exact_law _ _ _ _ pos).mp p).2

theorem tableCheck (n h s : Nat) (c : View) (w : Matrix) (owner back : View)
    (p : LiveGroups n c)
    (e : allTests n (fun i => allTests (c i) (fun x =>
      decide (Early s w i x<h) && decide (Late s w i x<s) &&
      sameN (owner (Early s w i x)) i && sameN (back (w i x)) x))=true) :
    Letters n h s c (Early s w) (Late s w) := by
  have oneRow (i x : Nat) (a : i<n) (l : x<c i) :
      (Early s w i x<h ∧ Late s w i x<s) ∧ owner (Early s w i x)=i ∧ back (w i x)=x := by
    have t := (allTests_iff _ _).mp ((allTests_iff _ _).mp e i a) x l
    simp only [Bool.and_eq_true,sameN,decide_eq_true_iff] at t
    exact ⟨t.1.1,t.1.2,t.2⟩
  refine ⟨p,fun i a x l => (oneRow i x a l).1,?_⟩
  intro i j x y a b l m eq
  obtain ⟨u,v⟩ := (oneRow i x a l).2
  obtain ⟨z,t⟩ := (oneRow j y b m).2
  unfold eqN at eq
  rw [eq] at u
  refine ⟨u.symm.trans z,?_⟩
  intro low
  have data : w i x=w j y := by
    unfold Early at eq
    unfold eqN Late at low
    exact (Nat.div_add_mod (w i x) s).symm.trans (by rw [eq,low,Nat.div_add_mod])
  rw [data] at v
  exact v.symm.trans t

theorem resultCheck (n h s : Nat) (c : View) (w : Matrix) (used loss : Nat) (byGroup : View)
    (r : Letters n h s c (Early s w) (Late s w))
    (u : Heads n h (Loads c (Early s w))=used)
    (e : Seen n c (Early s w)=loss)
    (scores : allTests n (fun i => sameN (Differences (c i) (Early s w i)) (byGroup i))=true) :
    Report n h s c (Loads c (Early s w)) ∧ Heads n h (Loads c (Early s w))=used ∧
    Seen n c (Early s w)=loss ∧ (∀ i,i<n → Differences (c i) (Early s w i)=byGroup i) :=
  ⟨observation_law _ _ _ _ _ _ r,u,e,
   fun i hi => of_decide_eq_true ((allTests_iff _ _).mp scores i hi)⟩

theorem conflictCheck (n h s : Nat) (c : View) (w : Matrix) (i j x y : Nat)
    (hi : decide (i<n)=true) (hj : decide (j<n)=true)
    (hx : decide (x<c i)=true) (hy : decide (y<c j)=true)
    (same : Early s w i x=Early s w j y)
    (bad : decide (i≠j ∨ (Late s w i x=Late s w j y ∧ x≠y))=true) :
    ¬ Letters n h s c (Early s w) (Late s w) := by
  intro p
  obtain ⟨l,t⟩ := p.2.2 i j x y (show i<n from of_decide_eq_true hi)
    (show j<n from of_decide_eq_true hj) (show x<c i from of_decide_eq_true hx)
    (show y<c j from of_decide_eq_true hy) same
  rcases of_decide_eq_true bad with ne|⟨z,a⟩
  · exact ne l
  · exact a (t z)
def counts0 (i : Nat) : Nat := [1, 4, 10, 12, 8][i]?.getD 0
def needed0 (i : Nat) : Nat := [1, 1, 2, 2, 1][i]?.getD 0
def risk0 (i : Nat) : Nat := [0, 0, 16, 32, 0][i]?.getD 0
def words0 (i j : Nat) : Nat := (([[32], [40, 41, 42, 43], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [48, 49, 50, 51, 52, 53, 54, 55]][i]?.getD [])[j]?).getD 0
theorem positive_0 : LiveGroups 5 counts0 := by
  exact positiveCheck counts0 5 rfl
theorem limits_0 : power 3=8 ∧ power (6-3)=8 ∧ Demand 5 8 counts0=7 ∧ Floor 5 8 counts0=48 ∧ (∀ i,i<5 → Need 8 (counts0 i)=needed0 i ∧ Loss 8 (counts0 i)=risk0 i) ∧ (Binary 5 6 3 counts0 ↔ 7≤8) ∧ (∀ u v,Letters 5 8 8 counts0 u v → 48≤Seen 5 counts0 u) := by
  exact boundCheck 5 6 3 8 8 counts0 7 48 needed0 risk0 positive_0 rfl rfl rfl rfl rfl rfl rfl
theorem fit_0 : Letters 5 8 8 counts0 (Give 8 counts0) (Keep 8) ∧ Seen 5 counts0 (Give 8 counts0)=48 ∧ Heads 5 8 (Packed 8 counts0)=7 := by
  exact packingCheck 5 8 8 counts0 7 48 positive_0 rfl rfl rfl rfl
def who0 (i : Nat) : Nat := [2, 2, 3, 3, 0, 1, 4, 0][i]?.getD 0
def which0 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def actual0 (i : Nat) : Nat := [0, 0, 16, 32, 0][i]?.getD 0
theorem book_0 : Letters 5 8 8 counts0 (Early 8 words0) (Late 8 words0) := by
  exact tableCheck 5 8 8 counts0 words0 who0 which0 positive_0 rfl
theorem obs_0 : Report 5 8 8 counts0 (Loads counts0 (Early 8 words0)) ∧ Heads 5 8 (Loads counts0 (Early 8 words0))=7 ∧ Seen 5 counts0 (Early 8 words0)=48 ∧ (∀ i,i<5 → Differences (counts0 i) (Early 8 words0 i)=actual0 i) := by
  exact resultCheck 5 8 8 counts0 words0 7 48 actual0 book_0 rfl rfl rfl
def counts1 (i : Nat) : Nat := [1, 4, 10, 12, 8][i]?.getD 0
def needed1 (i : Nat) : Nat := [1, 1, 2, 2, 1][i]?.getD 0
def risk1 (i : Nat) : Nat := [0, 0, 16, 32, 0][i]?.getD 0
def words1 (i j : Nat) : Nat := (([[32], [40, 41, 42, 43], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [48, 49, 50, 51, 52, 53, 54, 55]][i]?.getD [])[j]?).getD 0
theorem positive_1 : LiveGroups 5 counts1 := by
  exact positiveCheck counts1 5 rfl
theorem limits_1 : power 3=8 ∧ power (6-3)=8 ∧ Demand 5 8 counts1=7 ∧ Floor 5 8 counts1=48 ∧ (∀ i,i<5 → Need 8 (counts1 i)=needed1 i ∧ Loss 8 (counts1 i)=risk1 i) ∧ (Binary 5 6 3 counts1 ↔ 7≤8) ∧ (∀ u v,Letters 5 8 8 counts1 u v → 48≤Seen 5 counts1 u) := by
  exact boundCheck 5 6 3 8 8 counts1 7 48 needed1 risk1 positive_1 rfl rfl rfl rfl rfl rfl rfl
theorem fit_1 : Letters 5 8 8 counts1 (Give 8 counts1) (Keep 8) ∧ Seen 5 counts1 (Give 8 counts1)=48 ∧ Heads 5 8 (Packed 8 counts1)=7 := by
  exact packingCheck 5 8 8 counts1 7 48 positive_1 rfl rfl rfl rfl
def who1 (i : Nat) : Nat := [2, 2, 3, 3, 0, 1, 4, 0][i]?.getD 0
def which1 (i : Nat) : Nat := [0, 1, 2, 3, 4, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def actual1 (i : Nat) : Nat := [0, 0, 25, 32, 0][i]?.getD 0
theorem book_1 : Letters 5 8 8 counts1 (Early 8 words1) (Late 8 words1) := by
  exact tableCheck 5 8 8 counts1 words1 who1 which1 positive_1 rfl
theorem obs_1 : Report 5 8 8 counts1 (Loads counts1 (Early 8 words1)) ∧ Heads 5 8 (Loads counts1 (Early 8 words1))=7 ∧ Seen 5 counts1 (Early 8 words1)=57 ∧ (∀ i,i<5 → Differences (counts1 i) (Early 8 words1 i)=actual1 i) := by
  exact resultCheck 5 8 8 counts1 words1 7 57 actual1 book_1 rfl rfl rfl
def counts2 (i : Nat) : Nat := [1, 4, 10, 12, 8][i]?.getD 0
def needed2 (i : Nat) : Nat := [1, 1, 1, 1, 1][i]?.getD 0
def risk2 (i : Nat) : Nat := [0, 0, 0, 0, 0][i]?.getD 0
def words2 (i j : Nat) : Nat := (([[0], [16, 17, 18, 19], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [64, 65, 66, 67, 68, 69, 70, 71]][i]?.getD [])[j]?).getD 0
theorem positive_2 : LiveGroups 5 counts2 := by
  exact positiveCheck counts2 5 rfl
theorem limits_2 : power 3=8 ∧ power (7-3)=16 ∧ Demand 5 16 counts2=5 ∧ Floor 5 16 counts2=0 ∧ (∀ i,i<5 → Need 16 (counts2 i)=needed2 i ∧ Loss 16 (counts2 i)=risk2 i) ∧ (Binary 5 7 3 counts2 ↔ 5≤8) ∧ (∀ u v,Letters 5 8 16 counts2 u v → 0≤Seen 5 counts2 u) := by
  exact boundCheck 5 7 3 8 16 counts2 5 0 needed2 risk2 positive_2 rfl rfl rfl rfl rfl rfl rfl
theorem fit_2 : Letters 5 8 16 counts2 (Give 16 counts2) (Keep 16) ∧ Seen 5 counts2 (Give 16 counts2)=0 ∧ Heads 5 8 (Packed 16 counts2)=5 := by
  exact packingCheck 5 8 16 counts2 5 0 positive_2 rfl rfl rfl rfl
def who2 (i : Nat) : Nat := [0, 1, 2, 3, 4, 0, 0, 0][i]?.getD 0
def which2 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def actual2 (i : Nat) : Nat := [0, 0, 0, 0, 0][i]?.getD 0
theorem book_2 : Letters 5 8 16 counts2 (Early 16 words2) (Late 16 words2) := by
  exact tableCheck 5 8 16 counts2 words2 who2 which2 positive_2 rfl
theorem obs_2 : Report 5 8 16 counts2 (Loads counts2 (Early 16 words2)) ∧ Heads 5 8 (Loads counts2 (Early 16 words2))=5 ∧ Seen 5 counts2 (Early 16 words2)=0 ∧ (∀ i,i<5 → Differences (counts2 i) (Early 16 words2 i)=actual2 i) := by
  exact resultCheck 5 8 16 counts2 words2 5 0 actual2 book_2 rfl rfl rfl
def counts3 (i : Nat) : Nat := [1, 4, 10, 12, 8][i]?.getD 0
def needed3 (i : Nat) : Nat := [1, 1, 1, 1, 1][i]?.getD 0
def risk3 (i : Nat) : Nat := [0, 0, 0, 0, 0][i]?.getD 0
def words3 (i j : Nat) : Nat := (([[32], [40, 41, 42, 43], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [48, 49, 50, 51, 52, 53, 54, 55]][i]?.getD [])[j]?).getD 0
theorem positive_3 : LiveGroups 5 counts3 := by
  exact positiveCheck counts3 5 rfl
theorem limits_3 : power 2=4 ∧ power (6-2)=16 ∧ Demand 5 16 counts3=5 ∧ Floor 5 16 counts3=0 ∧ (∀ i,i<5 → Need 16 (counts3 i)=needed3 i ∧ Loss 16 (counts3 i)=risk3 i) ∧ (Binary 5 6 2 counts3 ↔ 5≤4) ∧ (∀ u v,Letters 5 4 16 counts3 u v → 0≤Seen 5 counts3 u) := by
  exact boundCheck 5 6 2 4 16 counts3 5 0 needed3 risk3 positive_3 rfl rfl rfl rfl rfl rfl rfl
theorem fit_3 : ¬ (∃ u v,Letters 5 4 16 counts3 u v) := by
  exact overCheck 5 4 16 counts3 rfl rfl
theorem book_3 : ¬ Letters 5 4 16 counts3 (Early 16 words3) (Late 16 words3) := by
  exact conflictCheck 5 4 16 counts3 words3 0 1 0 0 rfl rfl rfl rfl rfl rfl
def counts4 (i : Nat) : Nat := [1, 4, 10, 12, 8][i]?.getD 0
def needed4 (i : Nat) : Nat := [1, 1, 3, 3, 2][i]?.getD 0
def risk4 (i : Nat) : Nat := [0, 0, 32, 48, 16][i]?.getD 0
def words4 (i j : Nat) : Nat := (([[32], [40, 41, 42, 43], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [48, 49, 50, 51, 52, 53, 54, 55]][i]?.getD [])[j]?).getD 0
theorem positive_4 : LiveGroups 5 counts4 := by
  exact positiveCheck counts4 5 rfl
theorem limits_4 : power 4=16 ∧ power (6-4)=4 ∧ Demand 5 4 counts4=10 ∧ Floor 5 4 counts4=96 ∧ (∀ i,i<5 → Need 4 (counts4 i)=needed4 i ∧ Loss 4 (counts4 i)=risk4 i) ∧ (Binary 5 6 4 counts4 ↔ 10≤16) ∧ (∀ u v,Letters 5 16 4 counts4 u v → 96≤Seen 5 counts4 u) := by
  exact boundCheck 5 6 4 16 4 counts4 10 96 needed4 risk4 positive_4 rfl rfl rfl rfl rfl rfl rfl
theorem fit_4 : Letters 5 16 4 counts4 (Give 4 counts4) (Keep 4) ∧ Seen 5 counts4 (Give 4 counts4)=96 ∧ Heads 5 16 (Packed 4 counts4)=10 := by
  exact packingCheck 5 16 4 counts4 10 96 positive_4 rfl rfl rfl rfl
def who4 (i : Nat) : Nat := [2, 2, 2, 0, 3, 3, 3, 0, 0, 0, 1, 0, 4, 4, 0, 0][i]?.getD 0
def which4 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def actual4 (i : Nat) : Nat := [0, 0, 32, 48, 16][i]?.getD 0
theorem book_4 : Letters 5 16 4 counts4 (Early 4 words4) (Late 4 words4) := by
  exact tableCheck 5 16 4 counts4 words4 who4 which4 positive_4 rfl
theorem obs_4 : Report 5 16 4 counts4 (Loads counts4 (Early 4 words4)) ∧ Heads 5 16 (Loads counts4 (Early 4 words4))=10 ∧ Seen 5 counts4 (Early 4 words4)=96 ∧ (∀ i,i<5 → Differences (counts4 i) (Early 4 words4 i)=actual4 i) := by
  exact resultCheck 5 16 4 counts4 words4 10 96 actual4 book_4 rfl rfl rfl
def counts5 (i : Nat) : Nat := [2, 2][i]?.getD 0
def needed5 (i : Nat) : Nat := [1, 1][i]?.getD 0
def risk5 (i : Nat) : Nat := [0, 0][i]?.getD 0
def words5 (i j : Nat) : Nat := (([[0, 0], [4, 5]][i]?.getD [])[j]?).getD 0
theorem positive_5 : LiveGroups 2 counts5 := by
  exact positiveCheck counts5 2 rfl
theorem limits_5 : power 1=2 ∧ power (3-1)=4 ∧ Demand 2 4 counts5=2 ∧ Floor 2 4 counts5=0 ∧ (∀ i,i<2 → Need 4 (counts5 i)=needed5 i ∧ Loss 4 (counts5 i)=risk5 i) ∧ (Binary 2 3 1 counts5 ↔ 2≤2) ∧ (∀ u v,Letters 2 2 4 counts5 u v → 0≤Seen 2 counts5 u) := by
  exact boundCheck 2 3 1 2 4 counts5 2 0 needed5 risk5 positive_5 rfl rfl rfl rfl rfl rfl rfl
theorem fit_5 : Letters 2 2 4 counts5 (Give 4 counts5) (Keep 4) ∧ Seen 2 counts5 (Give 4 counts5)=0 ∧ Heads 2 2 (Packed 4 counts5)=2 := by
  exact packingCheck 2 2 4 counts5 2 0 positive_5 rfl rfl rfl rfl
theorem book_5 : ¬ Letters 2 2 4 counts5 (Early 4 words5) (Late 4 words5) := by
  exact conflictCheck 2 2 4 counts5 words5 0 0 0 1 rfl rfl rfl rfl rfl rfl
def counts6 (i : Nat) : Nat := [2, 2][i]?.getD 0
def needed6 (i : Nat) : Nat := [1, 1][i]?.getD 0
def risk6 (i : Nat) : Nat := [0, 0][i]?.getD 0
def words6 (i j : Nat) : Nat := (([[0, 1], [2, 3]][i]?.getD [])[j]?).getD 0
theorem positive_6 : LiveGroups 2 counts6 := by
  exact positiveCheck counts6 2 rfl
theorem limits_6 : power 1=2 ∧ power (3-1)=4 ∧ Demand 2 4 counts6=2 ∧ Floor 2 4 counts6=0 ∧ (∀ i,i<2 → Need 4 (counts6 i)=needed6 i ∧ Loss 4 (counts6 i)=risk6 i) ∧ (Binary 2 3 1 counts6 ↔ 2≤2) ∧ (∀ u v,Letters 2 2 4 counts6 u v → 0≤Seen 2 counts6 u) := by
  exact boundCheck 2 3 1 2 4 counts6 2 0 needed6 risk6 positive_6 rfl rfl rfl rfl rfl rfl rfl
theorem fit_6 : Letters 2 2 4 counts6 (Give 4 counts6) (Keep 4) ∧ Seen 2 counts6 (Give 4 counts6)=0 ∧ Heads 2 2 (Packed 4 counts6)=2 := by
  exact packingCheck 2 2 4 counts6 2 0 positive_6 rfl rfl rfl rfl
theorem book_6 : ¬ Letters 2 2 4 counts6 (Early 4 words6) (Late 4 words6) := by
  exact conflictCheck 2 2 4 counts6 words6 0 1 1 0 rfl rfl rfl rfl rfl rfl
def counts7 (i : Nat) : Nat := [1][i]?.getD 0
def needed7 (i : Nat) : Nat := [1][i]?.getD 0
def risk7 (i : Nat) : Nat := [0][i]?.getD 0
def words7 (i j : Nat) : Nat := (([[0]][i]?.getD [])[j]?).getD 0
theorem positive_7 : LiveGroups 1 counts7 := by
  exact positiveCheck counts7 1 rfl
theorem limits_7 : power 0=1 ∧ power (0-0)=1 ∧ Demand 1 1 counts7=1 ∧ Floor 1 1 counts7=0 ∧ (∀ i,i<1 → Need 1 (counts7 i)=needed7 i ∧ Loss 1 (counts7 i)=risk7 i) ∧ (Binary 1 0 0 counts7 ↔ 1≤1) ∧ (∀ u v,Letters 1 1 1 counts7 u v → 0≤Seen 1 counts7 u) := by
  exact boundCheck 1 0 0 1 1 counts7 1 0 needed7 risk7 positive_7 rfl rfl rfl rfl rfl rfl rfl
theorem fit_7 : Letters 1 1 1 counts7 (Give 1 counts7) (Keep 1) ∧ Seen 1 counts7 (Give 1 counts7)=0 ∧ Heads 1 1 (Packed 1 counts7)=1 := by
  exact packingCheck 1 1 1 counts7 1 0 positive_7 rfl rfl rfl rfl
def who7 (i : Nat) : Nat := [0][i]?.getD 0
def which7 (i : Nat) : Nat := [0][i]?.getD 0
def actual7 (i : Nat) : Nat := [0][i]?.getD 0
theorem book_7 : Letters 1 1 1 counts7 (Early 1 words7) (Late 1 words7) := by
  exact tableCheck 1 1 1 counts7 words7 who7 which7 positive_7 rfl
theorem obs_7 : Report 1 1 1 counts7 (Loads counts7 (Early 1 words7)) ∧ Heads 1 1 (Loads counts7 (Early 1 words7))=1 ∧ Seen 1 counts7 (Early 1 words7)=0 ∧ (∀ i,i<1 → Differences (counts7 i) (Early 1 words7 i)=actual7 i) := by
  exact resultCheck 1 1 1 counts7 words7 1 0 actual7 book_7 rfl rfl rfl
def counts8 (i : Nat) : Nat := [3, 2, 2][i]?.getD 0
def needed8 (i : Nat) : Nat := [1, 1, 1][i]?.getD 0
def risk8 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def words8 (i j : Nat) : Nat := (([[1, 2, 3], [7, 8], [12, 13]][i]?.getD [])[j]?).getD 0
theorem positive_8 : LiveGroups 3 counts8 := by
  exact positiveCheck counts8 3 rfl
theorem limits_8 : power 2=4 ∧ power (4-2)=4 ∧ Demand 3 4 counts8=3 ∧ Floor 3 4 counts8=0 ∧ (∀ i,i<3 → Need 4 (counts8 i)=needed8 i ∧ Loss 4 (counts8 i)=risk8 i) ∧ (Binary 3 4 2 counts8 ↔ 3≤4) ∧ (∀ u v,Letters 3 4 4 counts8 u v → 0≤Seen 3 counts8 u) := by
  exact boundCheck 3 4 2 4 4 counts8 3 0 needed8 risk8 positive_8 rfl rfl rfl rfl rfl rfl rfl
theorem fit_8 : Letters 3 4 4 counts8 (Give 4 counts8) (Keep 4) ∧ Seen 3 counts8 (Give 4 counts8)=0 ∧ Heads 3 4 (Packed 4 counts8)=3 := by
  exact packingCheck 3 4 4 counts8 3 0 positive_8 rfl rfl rfl rfl
def who8 (i : Nat) : Nat := [0, 1, 1, 2][i]?.getD 0
def which8 (i : Nat) : Nat := [0, 0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0][i]?.getD 0
def actual8 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
theorem book_8 : Letters 3 4 4 counts8 (Early 4 words8) (Late 4 words8) := by
  exact tableCheck 3 4 4 counts8 words8 who8 which8 positive_8 rfl
theorem obs_8 : Report 3 4 4 counts8 (Loads counts8 (Early 4 words8)) ∧ Heads 3 4 (Loads counts8 (Early 4 words8))=4 ∧ Seen 3 counts8 (Early 4 words8)=1 ∧ (∀ i,i<3 → Differences (counts8 i) (Early 4 words8 i)=actual8 i) := by
  exact resultCheck 3 4 4 counts8 words8 4 1 actual8 book_8 rfl rfl rfl
def counts9 (i : Nat) : Nat := [3, 2, 2][i]?.getD 0
def needed9 (i : Nat) : Nat := [1, 1, 1][i]?.getD 0
def risk9 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def words9 (i j : Nat) : Nat := (([[1, 2, 3], [4, 5], [12, 13]][i]?.getD [])[j]?).getD 0
theorem positive_9 : LiveGroups 3 counts9 := by
  exact positiveCheck counts9 3 rfl
theorem limits_9 : power 2=4 ∧ power (4-2)=4 ∧ Demand 3 4 counts9=3 ∧ Floor 3 4 counts9=0 ∧ (∀ i,i<3 → Need 4 (counts9 i)=needed9 i ∧ Loss 4 (counts9 i)=risk9 i) ∧ (Binary 3 4 2 counts9 ↔ 3≤4) ∧ (∀ u v,Letters 3 4 4 counts9 u v → 0≤Seen 3 counts9 u) := by
  exact boundCheck 3 4 2 4 4 counts9 3 0 needed9 risk9 positive_9 rfl rfl rfl rfl rfl rfl rfl
theorem fit_9 : Letters 3 4 4 counts9 (Give 4 counts9) (Keep 4) ∧ Seen 3 counts9 (Give 4 counts9)=0 ∧ Heads 3 4 (Packed 4 counts9)=3 := by
  exact packingCheck 3 4 4 counts9 3 0 positive_9 rfl rfl rfl rfl
def who9 (i : Nat) : Nat := [0, 1, 0, 2][i]?.getD 0
def which9 (i : Nat) : Nat := [0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0][i]?.getD 0
def actual9 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
theorem book_9 : Letters 3 4 4 counts9 (Early 4 words9) (Late 4 words9) := by
  exact tableCheck 3 4 4 counts9 words9 who9 which9 positive_9 rfl
theorem obs_9 : Report 3 4 4 counts9 (Loads counts9 (Early 4 words9)) ∧ Heads 3 4 (Loads counts9 (Early 4 words9))=3 ∧ Seen 3 counts9 (Early 4 words9)=0 ∧ (∀ i,i<3 → Differences (counts9 i) (Early 4 words9 i)=actual9 i) := by
  exact resultCheck 3 4 4 counts9 words9 3 0 actual9 book_9 rfl rfl rfl
def counts10 (i : Nat) : Nat := [4][i]?.getD 0
def needed10 (i : Nat) : Nat := [4][i]?.getD 0
def risk10 (i : Nat) : Nat := [6][i]?.getD 0
def words10 (i j : Nat) : Nat := (([[0, 1, 2, 3]][i]?.getD [])[j]?).getD 0
theorem positive_10 : LiveGroups 1 counts10 := by
  exact positiveCheck counts10 1 rfl
theorem limits_10 : power 2=4 ∧ power (2-2)=1 ∧ Demand 1 1 counts10=4 ∧ Floor 1 1 counts10=6 ∧ (∀ i,i<1 → Need 1 (counts10 i)=needed10 i ∧ Loss 1 (counts10 i)=risk10 i) ∧ (Binary 1 2 2 counts10 ↔ 4≤4) ∧ (∀ u v,Letters 1 4 1 counts10 u v → 6≤Seen 1 counts10 u) := by
  exact boundCheck 1 2 2 4 1 counts10 4 6 needed10 risk10 positive_10 rfl rfl rfl rfl rfl rfl rfl
theorem fit_10 : Letters 1 4 1 counts10 (Give 1 counts10) (Keep 1) ∧ Seen 1 counts10 (Give 1 counts10)=6 ∧ Heads 1 4 (Packed 1 counts10)=4 := by
  exact packingCheck 1 4 1 counts10 4 6 positive_10 rfl rfl rfl rfl
def who10 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
def which10 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def actual10 (i : Nat) : Nat := [6][i]?.getD 0
theorem book_10 : Letters 1 4 1 counts10 (Early 1 words10) (Late 1 words10) := by
  exact tableCheck 1 4 1 counts10 words10 who10 which10 positive_10 rfl
theorem obs_10 : Report 1 4 1 counts10 (Loads counts10 (Early 1 words10)) ∧ Heads 1 4 (Loads counts10 (Early 1 words10))=4 ∧ Seen 1 counts10 (Early 1 words10)=6 ∧ (∀ i,i<1 → Differences (counts10 i) (Early 1 words10 i)=actual10 i) := by
  exact resultCheck 1 4 1 counts10 words10 4 6 actual10 book_10 rfl rfl rfl
def counts11 (i : Nat) : Nat := [4][i]?.getD 0
def needed11 (i : Nat) : Nat := [1][i]?.getD 0
def risk11 (i : Nat) : Nat := [0][i]?.getD 0
def words11 (i j : Nat) : Nat := (([[0, 1, 2, 3]][i]?.getD [])[j]?).getD 0
theorem positive_11 : LiveGroups 1 counts11 := by
  exact positiveCheck counts11 1 rfl
theorem limits_11 : power 0=1 ∧ power (2-0)=4 ∧ Demand 1 4 counts11=1 ∧ Floor 1 4 counts11=0 ∧ (∀ i,i<1 → Need 4 (counts11 i)=needed11 i ∧ Loss 4 (counts11 i)=risk11 i) ∧ (Binary 1 2 0 counts11 ↔ 1≤1) ∧ (∀ u v,Letters 1 1 4 counts11 u v → 0≤Seen 1 counts11 u) := by
  exact boundCheck 1 2 0 1 4 counts11 1 0 needed11 risk11 positive_11 rfl rfl rfl rfl rfl rfl rfl
theorem fit_11 : Letters 1 1 4 counts11 (Give 4 counts11) (Keep 4) ∧ Seen 1 counts11 (Give 4 counts11)=0 ∧ Heads 1 1 (Packed 4 counts11)=1 := by
  exact packingCheck 1 1 4 counts11 1 0 positive_11 rfl rfl rfl rfl
def who11 (i : Nat) : Nat := [0][i]?.getD 0
def which11 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def actual11 (i : Nat) : Nat := [0][i]?.getD 0
theorem book_11 : Letters 1 1 4 counts11 (Early 4 words11) (Late 4 words11) := by
  exact tableCheck 1 1 4 counts11 words11 who11 which11 positive_11 rfl
theorem obs_11 : Report 1 1 4 counts11 (Loads counts11 (Early 4 words11)) ∧ Heads 1 1 (Loads counts11 (Early 4 words11))=1 ∧ Seen 1 counts11 (Early 4 words11)=0 ∧ (∀ i,i<1 → Differences (counts11 i) (Early 4 words11 i)=actual11 i) := by
  exact resultCheck 1 1 4 counts11 words11 1 0 actual11 book_11 rfl rfl rfl
def counts12 (i : Nat) : Nat := [4, 4][i]?.getD 0
def needed12 (i : Nat) : Nat := [1, 1][i]?.getD 0
def risk12 (i : Nat) : Nat := [0, 0][i]?.getD 0
def words12 (i j : Nat) : Nat := (([[0, 1, 2, 3], [4, 5, 6, 7]][i]?.getD [])[j]?).getD 0
theorem positive_12 : LiveGroups 2 counts12 := by
  exact positiveCheck counts12 2 rfl
theorem limits_12 : power 1=2 ∧ power (3-1)=4 ∧ Demand 2 4 counts12=2 ∧ Floor 2 4 counts12=0 ∧ (∀ i,i<2 → Need 4 (counts12 i)=needed12 i ∧ Loss 4 (counts12 i)=risk12 i) ∧ (Binary 2 3 1 counts12 ↔ 2≤2) ∧ (∀ u v,Letters 2 2 4 counts12 u v → 0≤Seen 2 counts12 u) := by
  exact boundCheck 2 3 1 2 4 counts12 2 0 needed12 risk12 positive_12 rfl rfl rfl rfl rfl rfl rfl
theorem fit_12 : Letters 2 2 4 counts12 (Give 4 counts12) (Keep 4) ∧ Seen 2 counts12 (Give 4 counts12)=0 ∧ Heads 2 2 (Packed 4 counts12)=2 := by
  exact packingCheck 2 2 4 counts12 2 0 positive_12 rfl rfl rfl rfl
def who12 (i : Nat) : Nat := [0, 1][i]?.getD 0
def which12 (i : Nat) : Nat := [0, 1, 2, 3, 0, 1, 2, 3][i]?.getD 0
def actual12 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem book_12 : Letters 2 2 4 counts12 (Early 4 words12) (Late 4 words12) := by
  exact tableCheck 2 2 4 counts12 words12 who12 which12 positive_12 rfl
theorem obs_12 : Report 2 2 4 counts12 (Loads counts12 (Early 4 words12)) ∧ Heads 2 2 (Loads counts12 (Early 4 words12))=2 ∧ Seen 2 counts12 (Early 4 words12)=0 ∧ (∀ i,i<2 → Differences (counts12 i) (Early 4 words12 i)=actual12 i) := by
  exact resultCheck 2 2 4 counts12 words12 2 0 actual12 book_12 rfl rfl rfl
def counts13 (i : Nat) : Nat := [1, 1][i]?.getD 0
def needed13 (i : Nat) : Nat := [1, 1][i]?.getD 0
def risk13 (i : Nat) : Nat := [0, 0][i]?.getD 0
def words13 (i j : Nat) : Nat := (([[0], [1]][i]?.getD [])[j]?).getD 0
theorem positive_13 : LiveGroups 2 counts13 := by
  exact positiveCheck counts13 2 rfl
theorem limits_13 : power 0=1 ∧ power (2-0)=4 ∧ Demand 2 4 counts13=2 ∧ Floor 2 4 counts13=0 ∧ (∀ i,i<2 → Need 4 (counts13 i)=needed13 i ∧ Loss 4 (counts13 i)=risk13 i) ∧ (Binary 2 2 0 counts13 ↔ 2≤1) ∧ (∀ u v,Letters 2 1 4 counts13 u v → 0≤Seen 2 counts13 u) := by
  exact boundCheck 2 2 0 1 4 counts13 2 0 needed13 risk13 positive_13 rfl rfl rfl rfl rfl rfl rfl
theorem fit_13 : ¬ (∃ u v,Letters 2 1 4 counts13 u v) := by
  exact overCheck 2 1 4 counts13 rfl rfl
theorem book_13 : ¬ Letters 2 1 4 counts13 (Early 4 words13) (Late 4 words13) := by
  exact conflictCheck 2 1 4 counts13 words13 0 1 0 0 rfl rfl rfl rfl rfl rfl
