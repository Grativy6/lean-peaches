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
def needed0 (i : Nat) : Nat := [1, 1, 1, 1, 1][i]?.getD 0
def risk0 (i : Nat) : Nat := [0, 0, 0, 0, 0][i]?.getD 0
def words0 (i j : Nat) : Nat := (([[0], [16, 17, 18, 19], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [64, 65, 66, 67, 68, 69, 70, 71]][i]?.getD [])[j]?).getD 0
theorem positive_0 : LiveGroups 5 counts0 := by
  exact positiveCheck counts0 5 rfl
theorem limits_0 : power 3=8 ∧ power (7-3)=16 ∧ Demand 5 16 counts0=5 ∧ Floor 5 16 counts0=0 ∧ (∀ i,i<5 → Need 16 (counts0 i)=needed0 i ∧ Loss 16 (counts0 i)=risk0 i) ∧ (Binary 5 7 3 counts0 ↔ 5≤8) ∧ (∀ u v,Letters 5 8 16 counts0 u v → 0≤Seen 5 counts0 u) := by
  exact boundCheck 5 7 3 8 16 counts0 5 0 needed0 risk0 positive_0 rfl rfl rfl rfl rfl rfl rfl
theorem fit_0 : Letters 5 8 16 counts0 (Give 16 counts0) (Keep 16) ∧ Seen 5 counts0 (Give 16 counts0)=0 ∧ Heads 5 8 (Packed 16 counts0)=5 := by
  exact packingCheck 5 8 16 counts0 5 0 positive_0 rfl rfl rfl rfl
def who0 (i : Nat) : Nat := [0, 1, 2, 3, 4, 0, 0, 0][i]?.getD 0
def which0 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def actual0 (i : Nat) : Nat := [0, 0, 0, 0, 0][i]?.getD 0
theorem book_0 : Letters 5 8 16 counts0 (Early 16 words0) (Late 16 words0) := by
  exact tableCheck 5 8 16 counts0 words0 who0 which0 positive_0 rfl
theorem obs_0 : Report 5 8 16 counts0 (Loads counts0 (Early 16 words0)) ∧ Heads 5 8 (Loads counts0 (Early 16 words0))=5 ∧ Seen 5 counts0 (Early 16 words0)=0 ∧ (∀ i,i<5 → Differences (counts0 i) (Early 16 words0 i)=actual0 i) := by
  exact resultCheck 5 8 16 counts0 words0 5 0 actual0 book_0 rfl rfl rfl
