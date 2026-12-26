import DecisionTime
open RunNames LineItems EveryQuote DecisionTime
set_option maxRecDepth 8192

def allTests : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | x+1, p => allTests x p && p x
private theorem allTests_iff (n : Nat) (p : Nat → Bool) :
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

def oneTest : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | x+1, p => oneTest x p || p x
private theorem oneTest_sound (n : Nat) (p : Nat → Bool) (yes : oneTest n p=true) :
    ∃i,i<n ∧ p i=true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [oneTest,Bool.or_eq_true] at yes
    rcases yes with u|u
    · obtain ⟨i,h,e⟩ := ih u
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,u⟩

private theorem sub_size {t : Nat} {a b : Mark}
    (s : EveryQuote.Sub t a b) : size t a ≤ size t b := by
  induction t with
  | zero => simp [size]
  | succ t ih =>
    have l := ih (fun x h => s x (Nat.lt_succ_of_lt h))
    have r : a t = true → b t = true := s t (Nat.lt_succ_self t)
    cases u : a t <;> cases v : b t <;> simp [size,u,v] <;> first | omega | simp [u,v] at r

def strict (m : Nat) (r : View) :=
  allTests m (fun i => decide (r i<m) &&
    allTests m (fun j => !(sameN (r i) (r j)) || sameN i j))
def served (t k m : Nat) (d : Menu) (f : Mark) :=
  allTests m (fun i => allTests (Ways t k) (fun b =>
    oneTest m (fun j => f j && Reads t d j (Trim t k d i b))))
def excludes (t m : Nat) (d : Menu) (f : Mark) (i : Nat) (a : Mark) :=
  allTests m (fun j => sameN i j || (!Reads t d j a || !f j))
def future (r : View) (i : Nat) : Mark := fun j => decide (r i≤r j)
def valid (t k m : Nat) (d : Menu) (r : View) (f : Mark) (p : View) :=
  allTests m (fun i => !f i ||
    (decide (p i < Ways t k) &&
     (excludes t m d f i (Trim t k d i (p i)) &&
      excludes t m d (future r i) i (Trim t k d i (p i)))))
def Decision (t k m : Nat) (d : Menu) (r : View) (f : Mark) (p : View) :=
  Order m r ∧ Ends t k m d r f ∧
  ∀i, i<m → f i=true → p i<Ways t k ∧ Timely t k m d r f i (Trim t k d i (p i))

private theorem is_order {m : Nat} {r : View} (ok : strict m r=true) : Order m r := by
  have both' := (allTests_iff _ _).mp ok
  constructor
  · intro i hi
    exact show r i<m from of_decide_eq_true ((Bool.and_eq_true _ _).mp (both' i hi)).1
  · intro i j hi hj e
    have v := (allTests_iff _ _).mp ((Bool.and_eq_true _ _).mp (both' i hi)).2 j hj
    change r i=r j at e
    simpa [sameN,e,eqN] using v

private theorem coverage {t k m : Nat} {d : Menu} {f : Mark}
    (ok : served t k m d f=true) : Covers t k m d f := by
  rintro a lim ⟨i,hi,matchA⟩
  obtain ⟨b,hb,u⟩ := spread_law t k a lim
  have h := (allTests_iff _ _).mp ((allTests_iff _ _).mp ok i hi) b hb
  obtain ⟨j,hj,both'⟩ := oneTest_sound _ _ h
  obtain ⟨on,yes⟩ := (Bool.and_eq_true _ _).mp both'
  exact ⟨j,hj,on,fun x hx lit' => (read_law _ _ _ _).mp yes x hx
    ((Bool.and_eq_true _ _).mpr ⟨u _ hx lit',matchA _ hx lit'⟩)⟩

private theorem no_rival {t m : Nat} {d : Menu} {f : Mark} {i : Nat} {a : Mark}
    (ok : excludes t m d f i a=true) {j : Nat} (hj : j<m) (ne : i≠j)
    (pass : Accept t d j a) : f j=false := by
  have u := (allTests_iff _ _).mp ok j hj
  have v : Reads t d j a=true := (read_law _ _ _ _).mpr pass
  simpa [v,sameN,ne] using u

theorem private_now {t k m : Nat} {d : Menu} {f : Mark} {i b : Nat}
    (hb : b<Ways t k) (x : excludes t m d f i (Trim t k d i b)=true) :
    Alone t k m d f i (Trim t k d i b) := by
  have sub : EveryQuote.Sub t (Trim t k d i b) (card t k b) :=
    fun _ _ h => ((Bool.and_eq_true _ _).mp h).1
  have price : size t (card t k b)=min t k := size_law t k b hb
  exact ⟨Nat.le_trans (sub_size sub) (by omega),
    fun _ _ h => ((Bool.and_eq_true _ _).mp h).2,fun _ hj ne pass => no_rival x hj ne pass⟩

theorem certify (t k m : Nat) (d : Menu) (r : View) (f : Mark) (p : View)
    (a : strict m r=true) (b : served t k m d f=true) (c : valid t k m d r f p=true) :
    Decision t k m d r f p := by
  have ord := is_order a
  have good : ∀i,i<m → f i=true → p i<Ways t k ∧ Timely t k m d r f i (Trim t k d i (p i)) := by
    intro i hi held
    have h := (allTests_iff _ _).mp c i hi
    simp only [held,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1,private_now h.1 h.2.1,?_⟩
    intro j hj ne pass
    have no := no_rival h.2.2 hj ne pass
    simp [future] at no
    exact no
  exact ⟨ord,(receipt_law _ _ _ _ _ _ ord).mpr
    ⟨coverage b,fun i hi hold => ⟨_,(good i hi hold).2⟩⟩,good⟩

theorem wrong_list {t k m : Nat} {d : Menu} {r : View} {f : Mark} {p : View}
    (ok : Decision t k m d r f p) (z : Mark) (i : Nat)
    (hi : i<m) (bad : f i≠z i) : ¬Ends t k m d r z := by
  intro no
  exact bad (Eq.trans (Eq.symm (ok.2.1 i hi)) (no i hi))

theorem still_there {t k m : Nat} {d : Menu} {f : Mark} {i j : Nat} {a : Mark}
    (hj : j<m) (neq : i≠j) (yes : Reads t d j a=true) (keep : f j=true) :
    ¬Alone t k m d f i a := by
  intro p
  exact Bool.noConfusion (Eq.trans keep.symm (p.2.2 j hj neq ((read_law _ _ _ _).mp yes)))

theorem too_late {t k m : Nat} {d : Menu} {r : View} {f : Mark} {i j b : Nat}
    (hb : b<Ways t k) (x : excludes t m d f i (Trim t k d i b)=true)
    (hj : j<m) (ne : i≠j) (yes : Reads t d j (Trim t k d i b)=true) (delay : r i≤r j) :
    Alone t k m d f i (Trim t k d i b) ∧ ¬Timely t k m d r f i (Trim t k d i b) :=
  ⟨private_now hb x,fun h => Nat.not_lt.mpr delay (h.2 j hj ne ((read_law _ _ _ _).mp yes))⟩

def raw0 (i x : Nat) : Bool := ([[true, false, false], [false, true, false], [true, false, true]][i]?.getD [])[x]?.getD false
def rank0 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def ending0 (i : Nat) : Bool := [true, true, false][i]?.getD false
def reasons0 (i : Nat) : Nat := [2, 0, 0][i]?.getD 0
theorem report_0 : Decision 3 2 3 raw0 rank0 ending0 reasons0 := by
  exact certify 3 2 3 raw0 rank0 ending0 reasons0 rfl rfl rfl
theorem objection_0 : Alone 3 2 3 raw0 ending0 0 (Trim 3 2 raw0 0 0) ∧ ¬Timely 3 2 3 raw0 rank0 ending0 0 (Trim 3 2 raw0 0 0) := by
  exact too_late (j:=2) (by decide) rfl (by decide) (by decide) rfl (by decide)

def raw1 (i x : Nat) : Bool := ([[true, false, false], [false, true, false], [true, false, true]][i]?.getD [])[x]?.getD false
def rank1 (i : Nat) : Nat := [1, 2, 0][i]?.getD 0
def ending1 (i : Nat) : Bool := [true, true, false][i]?.getD false
def reasons1 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
theorem report_1 : Decision 3 2 3 raw1 rank1 ending1 reasons1 := by
  exact certify 3 2 3 raw1 rank1 ending1 reasons1 rfl rfl rfl

def raw2 (i x : Nat) : Bool := ([[true, false, false], [false, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
def rank2 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def ending2 (i : Nat) : Bool := [true, false, true][i]?.getD false
def reasons2 (i : Nat) : Nat := [2, 0, 0][i]?.getD 0
theorem report_2 : Decision 3 1 3 raw2 rank2 ending2 reasons2 := by
  exact certify 3 1 3 raw2 rank2 ending2 reasons2 rfl rfl rfl
theorem objection_2 : Alone 3 1 3 raw2 ending2 0 (Trim 3 1 raw2 0 1) ∧ ¬Timely 3 1 3 raw2 rank2 ending2 0 (Trim 3 1 raw2 0 1) := by
  exact too_late (j:=1) (by decide) rfl (by decide) (by decide) rfl (by decide)

def raw3 (i x : Nat) : Bool := ([[false, false], [false, true]][i]?.getD [])[x]?.getD false
def rank3 (i : Nat) : Nat := [0, 1][i]?.getD 0
def ending3 (i : Nat) : Bool := [true, false][i]?.getD false
def reasons3 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem report_3 : Decision 2 1 2 raw3 rank3 ending3 reasons3 := by
  exact certify 2 1 2 raw3 rank3 ending3 reasons3 rfl rfl rfl
theorem objection_3 : Alone 2 1 2 raw3 ending3 0 (Trim 2 1 raw3 0 0) ∧ ¬Timely 2 1 2 raw3 rank3 ending3 0 (Trim 2 1 raw3 0 0) := by
  exact too_late (j:=1) (by decide) rfl (by decide) (by decide) rfl (by decide)

def raw4 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def rank4 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
def ending4 (i : Nat) : Bool := [true, true, true, false][i]?.getD false
def reasons4 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
theorem report_4 : Decision 4 1 4 raw4 rank4 ending4 reasons4 := by
  exact certify 4 1 4 raw4 rank4 ending4 reasons4 rfl rfl rfl
theorem objection_4 : ¬Alone 4 1 4 raw4 ending4 0 (Trim 4 1 raw4 0 0) := by
  exact still_there (j:=1) (by decide) (by decide) rfl rfl

def raw5 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def rank5 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def ending5 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def reasons5 (i : Nat) : Nat := [0, 0, 0, 1][i]?.getD 0
theorem report_5 : Decision 4 1 4 raw5 rank5 ending5 reasons5 := by
  exact certify 4 1 4 raw5 rank5 ending5 reasons5 rfl rfl rfl
def wanted5 (i : Nat) : Bool := [true, true, true, false][i]?.getD false
theorem objection_5 : ¬Ends 4 1 4 raw5 rank5 wanted5 := by
  exact wrong_list report_5 wanted5 0 (by decide) (by decide)

def raw6 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def rank6 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
def ending6 (i : Nat) : Bool := [true, true, true, false][i]?.getD false
def reasons6 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
theorem report_6 : Decision 4 1 4 raw6 rank6 ending6 reasons6 := by
  exact certify 4 1 4 raw6 rank6 ending6 reasons6 rfl rfl rfl

def raw7 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def rank7 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
def ending7 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
def reasons7 (i : Nat) : Nat := [0, 1, 3, 2][i]?.getD 0
theorem report_7 : Decision 4 2 4 raw7 rank7 ending7 reasons7 := by
  exact certify 4 2 4 raw7 rank7 ending7 reasons7 rfl rfl rfl
def wanted7 (i : Nat) : Bool := [true, true, true, false][i]?.getD false
theorem objection_7 : ¬Ends 4 2 4 raw7 rank7 wanted7 := by
  exact wrong_list report_7 wanted7 3 (by decide) (by decide)

def raw8 (i x : Nat) : Bool := ([[false, false], [false, true]][i]?.getD [])[x]?.getD false
def rank8 (i : Nat) : Nat := [0, 1][i]?.getD 0
def ending8 (i : Nat) : Bool := [true, false][i]?.getD false
def reasons8 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem report_8 : Decision 2 1 2 raw8 rank8 ending8 reasons8 := by
  exact certify 2 1 2 raw8 rank8 ending8 reasons8 rfl rfl rfl
def wanted8 (i : Nat) : Bool := [true, true][i]?.getD false
theorem objection_8 : ¬Ends 2 1 2 raw8 rank8 wanted8 := by
  exact wrong_list report_8 wanted8 1 (by decide) (by decide)

def raw9 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def rank9 (i : Nat) : Nat := [][i]?.getD 0
def ending9 (i : Nat) : Bool := [][i]?.getD false
def reasons9 (i : Nat) : Nat := [][i]?.getD 0
theorem report_9 : Decision 0 0 0 raw9 rank9 ending9 reasons9 := by
  exact certify 0 0 0 raw9 rank9 ending9 reasons9 rfl rfl rfl

def raw10 (i x : Nat) : Bool := ([[], []][i]?.getD [])[x]?.getD false
def rank10 (i : Nat) : Nat := [0, 1][i]?.getD 0
def ending10 (i : Nat) : Bool := [false, true][i]?.getD false
def reasons10 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem report_10 : Decision 0 2 2 raw10 rank10 ending10 reasons10 := by
  exact certify 0 2 2 raw10 rank10 ending10 reasons10 rfl rfl rfl

def raw11 (i x : Nat) : Bool := ([[true, true], [false, false]][i]?.getD [])[x]?.getD false
def rank11 (i : Nat) : Nat := [1, 0][i]?.getD 0
def ending11 (i : Nat) : Bool := [true, false][i]?.getD false
def reasons11 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem report_11 : Decision 2 0 2 raw11 rank11 ending11 reasons11 := by
  exact certify 2 0 2 raw11 rank11 ending11 reasons11 rfl rfl rfl

def raw12 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
def rank12 (i : Nat) : Nat := [0, 1][i]?.getD 0
def ending12 (i : Nat) : Bool := [true, true][i]?.getD false
def reasons12 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem report_12 : Decision 2 5 2 raw12 rank12 ending12 reasons12 := by
  exact certify 2 5 2 raw12 rank12 ending12 reasons12 rfl rfl rfl

def raw13 (i x : Nat) : Bool := ([[true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true]][i]?.getD [])[x]?.getD false
def rank13 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def ending13 (i : Nat) : Bool := [false, false, true, true, true][i]?.getD false
def reasons13 (i : Nat) : Nat := [0, 0, 9, 8, 5][i]?.getD 0
theorem report_13 : Decision 5 2 5 raw13 rank13 ending13 reasons13 := by
  exact certify 5 2 5 raw13 rank13 ending13 reasons13 rfl rfl rfl
