import OmissionClock
open RunNames LineItems EveryQuote DecisionTime OmissionClock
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

def strict (m : Nat) (r : View) :=
  allTests m (fun i => decide (r i<m) &&
    allTests m (fun j => !(sameN (r i) (r j)) || sameN i j))
def served (t k m : Nat) (d : Menu) (f : Mark) :=
  allTests m (fun i => allTests (Ways t k) (fun b =>
    oneTest m (fun j => f j && Reads t d j (Trim t k d i b))))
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

def arranged (raw : Menu) (f : View) : Menu := fun j => raw (f j)
def thresholds (t k b n : Nat) (d : Menu) (h : View) :=
  allTests n fun i =>
    Lock t k (b+n) d (Remaining b) (b+i) &&
    (sameN (h i) (Rise t k b n d i) &&
      allTests n (fun j => decide (j≤i) || decide (h j≤h i)))
def Inventory (t k b n : Nat) (raw : Menu) (f h : View) (total : Nat) :=
  let d := arranged raw f
  Order (b+n) f ∧ FinalOnly t k (b+n) d (Remaining b) ∧ Release t k b n d h ∧
  Sorted b n h ∧ Count b n h=total ∧ Enumerates b n h ∧
  (∀r,History t k b n d r ↔ Allowed b n h r)

theorem inventory (t k b n : Nat) (raw : Menu) (f h : View) (total : Nat)
    (a : strict (b+n) f=true) (u : served t k (b+n) (arranged raw f) (Remaining b)=true)
    (v : thresholds t k b n (arranged raw f) h=true) (e : Count b n h=total) :
    Inventory t k b n raw f h total := by
  let d := arranged raw f
  have atRow := (allTests_iff _ _).mp v
  have stable : FinalOnly t k (b+n) d (Remaining b) := by
    refine ⟨coverage u,?_⟩
    intro i hi on
    have ge : b≤i := by simpa [eqB,lit,Remaining,notB,ltBit] using on
    change i<b+n at hi
    have x := ((Bool.and_eq_true _ _).mp (atRow (i-b) (by omega))).1
    rw [Nat.add_sub_of_le ge] at x
    exact (lock_law _ _ _ _ _ _).mp x
  have rel : Release t k b n d h := by
    intro i hi
    have x := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (atRow i hi)).2).1
    have y : h i=Rise t k b n d i := of_decide_eq_true x
    rw [y]
    exact rise_law _ _ _ _ _ stable i hi
  have s : Sorted b n h := by
    refine ⟨fun i hi => (rel _ hi).1,?_⟩
    intro i j ij jn
    have x := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      (atRow i (Nat.lt_trans ij jn))).2).2
    have y := (allTests_iff _ _).mp x j jn
    have lt : i<j := ij
    simpa [Nat.not_le.mpr lt,leN] using y
  exact ⟨is_order a,stable,rel,s,e,count_law _ _ _ s,
    fun r => history_law t k b n d h r stable.1 rel⟩

def labelOK (b n : Nat) (h f : View) (z : Nat) (r : View) :=
  allTests (b+n) fun i => sameN (Unrank b n h z i) (r (f i))
def Sample (t k b n : Nat) (raw : Menu) (f h : View) (z : Nat) (r : View) :=
  Order (b+n) r ∧ z<Count b n h ∧ Agree (b+n) (Unrank b n h z) (fun i => r (f i)) ∧
    History t k b n (arranged raw f) (Unrank b n h z)

theorem sample {t k b n : Nat} {raw : Menu} {f h : View} {total : Nat}
    (p : Inventory t k b n raw f h total) (z : Nat) (r : View)
    (lt : z<total) (ord : strict (b+n) r=true) (ag : labelOK b n h f z r=true) :
    Sample t k b n raw f h z r := by
  obtain ⟨_,_,_,_,e,enum,lift'⟩ := p
  have hz : z<Count b n h := e.symm ▸ lt
  refine ⟨is_order ord,hz,?_,(lift' _).mpr (enum.1 z hz)⟩
  intro i hi
  exact show Unrank b n h z i=r (f i) from of_decide_eq_true ((allTests_iff _ _).mp ag i hi)

def Impossible (t k b n : Nat) (raw : Menu) (f : View) :=
  Order (b+n) f ∧ ∀r,¬History t k b n (arranged raw f) r

private theorem final_check {t k b n : Nat} {d : Menu} {r : View}
    (h : History t k b n d r) : FinalOnly t k (b+n) d (Remaining b) :=
  (reach_law _ _ _ _ _).mpr ⟨r,h.1,h.2.2⟩

theorem redundant (t k b n : Nat) (raw : Menu) (f : View) (i : Nat)
    (ord : strict (b+n) f=true) (hi : i<b+n) (held : b≤i)
    (u : Lock t k (b+n) (arranged raw f) (Remaining b) i=false) :
    Impossible t k b n raw f := by
  refine ⟨is_order ord,?_⟩
  intro r h
  have p := (final_check h).2 i hi (by simp [eqB,lit,Remaining,notB,ltBit,held])
  exact Bool.noConfusion (Eq.trans u.symm ((lock_law _ _ _ _ _ _).mpr p))

def emptyTest (t b n : Nat) (d : Menu) (a : Mark) :=
  allTests (b+n) fun i => !(Remaining b i && Reads t d i a)

theorem missing (t k b n : Nat) (raw : Menu) (f : View) (a : Mark) (i : Nat)
    (ord : strict (b+n) f=true) (hi : i<b+n) (small : size t a≤k)
    (yes : Reads t (arranged raw f) i a=true)
    (no : emptyTest t b n (arranged raw f) a=true) : Impossible t k b n raw f := by
  refine ⟨is_order ord,?_⟩
  intro r h
  obtain ⟨j,hj,on,ok⟩ := (final_check h).1 a small ⟨i,hi,(read_law _ _ _ _).mp yes⟩
  have v : Remaining b j=true := on
  have u : Reads t (arranged raw f) j a=true := (read_law _ _ _ _).mpr ok
  have bad := (allTests_iff _ _).mp no j hj
  simp [v,u] at bad

def raw0 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label0 (i : Nat) : Nat := [3, 4, 0, 1, 2][i]?.getD 0
def limit0 (i : Nat) : Nat := [2, 1, 0][i]?.getD 0
theorem report_0 : Inventory 4 1 2 3 raw0 label0 limit0 15 := by
  exact inventory 4 1 2 3 raw0 label0 limit0 15 rfl rfl rfl rfl
def rank0_0 (i : Nat) : Nat := [4, 2, 0, 1, 3][i]?.getD 0
theorem route_0_0 : Sample 4 1 2 3 raw0 label0 limit0 0 rank0_0 := by
  exact sample report_0 0 rank0_0 (by decide) rfl rfl
def rank0_7 (i : Nat) : Nat := [4, 3, 2, 0, 1][i]?.getD 0
theorem route_0_7 : Sample 4 1 2 3 raw0 label0 limit0 7 rank0_7 := by
  exact sample report_0 7 rank0_7 (by decide) rfl rfl
def rank0_14 (i : Nat) : Nat := [2, 3, 4, 0, 1][i]?.getD 0
theorem route_0_14 : Sample 4 1 2 3 raw0 label0 limit0 14 rank0_14 := by
  exact sample report_0 14 rank0_14 (by decide) rfl rfl

def raw1 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label1 (i : Nat) : Nat := [4, 3, 0, 1, 2][i]?.getD 0
def limit1 (i : Nat) : Nat := [2, 2, 0][i]?.getD 0
theorem report_1 : Inventory 4 1 2 3 raw1 label1 limit1 10 := by
  exact inventory 4 1 2 3 raw1 label1 limit1 10 rfl rfl rfl rfl
def rank1_0 (i : Nat) : Nat := [4, 3, 0, 2, 1][i]?.getD 0
theorem route_1_0 : Sample 4 1 2 3 raw1 label1 limit1 0 rank1_0 := by
  exact sample report_1 0 rank1_0 (by decide) rfl rfl
def rank1_5 (i : Nat) : Nat := [3, 4, 0, 2, 1][i]?.getD 0
theorem route_1_5 : Sample 4 1 2 3 raw1 label1 limit1 5 rank1_5 := by
  exact sample report_1 5 rank1_5 (by decide) rfl rfl
def rank1_9 (i : Nat) : Nat := [2, 3, 4, 1, 0][i]?.getD 0
theorem route_1_9 : Sample 4 1 2 3 raw1 label1 limit1 9 rank1_9 := by
  exact sample report_1 9 rank1_9 (by decide) rfl rfl

def raw2 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label2 (i : Nat) : Nat := [0, 1, 4, 3, 2][i]?.getD 0
def limit2 (i : Nat) : Nat := [2, 0][i]?.getD 0
theorem report_2 : Inventory 4 1 3 2 raw2 label2 limit2 10 := by
  exact inventory 4 1 3 2 raw2 label2 limit2 10 rfl rfl rfl rfl
def rank2_0 (i : Nat) : Nat := [1, 2, 0, 3, 4][i]?.getD 0
theorem route_2_0 : Sample 4 1 3 2 raw2 label2 limit2 0 rank2_0 := by
  exact sample report_2 0 rank2_0 (by decide) rfl rfl
def rank2_5 (i : Nat) : Nat := [1, 2, 0, 4, 3][i]?.getD 0
theorem route_2_5 : Sample 4 1 3 2 raw2 label2 limit2 5 rank2_5 := by
  exact sample report_2 5 rank2_5 (by decide) rfl rfl
def rank2_9 (i : Nat) : Nat := [0, 1, 4, 3, 2][i]?.getD 0
theorem route_2_9 : Sample 4 1 3 2 raw2 label2 limit2 9 rank2_9 := by
  exact sample report_2 9 rank2_9 (by decide) rfl rfl

def raw3 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label3 (i : Nat) : Nat := [3, 4, 0, 1, 2][i]?.getD 0
def test3 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
theorem report_3 : Impossible 4 2 2 3 raw3 label3 := by
  exact missing 4 2 2 3 raw3 label3 test3 0 rfl (by decide) (by decide) rfl rfl

def raw4 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label4 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
theorem report_4 : Impossible 4 1 0 5 raw4 label4 := by
  exact redundant 4 1 0 5 raw4 label4 0 rfl (by decide) (by decide) rfl

def raw5 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def label5 (i : Nat) : Nat := [][i]?.getD 0
def limit5 (i : Nat) : Nat := [][i]?.getD 0
theorem report_5 : Inventory 0 0 0 0 raw5 label5 limit5 1 := by
  exact inventory 0 0 0 0 raw5 label5 limit5 1 rfl rfl rfl rfl
def rank5_0 (i : Nat) : Nat := [][i]?.getD 0
theorem route_5_0 : Sample 0 0 0 0 raw5 label5 limit5 0 rank5_0 := by
  exact sample report_5 0 rank5_0 (by decide) rfl rfl

def raw6 (i x : Nat) : Bool := ([[]][i]?.getD [])[x]?.getD false
def label6 (i : Nat) : Nat := [0][i]?.getD 0
def test6 (i : Nat) : Bool := [][i]?.getD false
theorem report_6 : Impossible 0 0 1 0 raw6 label6 := by
  exact missing 0 0 1 0 raw6 label6 test6 0 rfl (by decide) (by decide) rfl rfl

def raw7 (i x : Nat) : Bool := ([[], [], []][i]?.getD [])[x]?.getD false
def label7 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
def limit7 (i : Nat) : Nat := [2][i]?.getD 0
theorem report_7 : Inventory 0 1 2 1 raw7 label7 limit7 1 := by
  exact inventory 0 1 2 1 raw7 label7 limit7 1 rfl rfl rfl rfl
def rank7_0 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
theorem route_7_0 : Sample 0 1 2 1 raw7 label7 limit7 0 rank7_0 := by
  exact sample report_7 0 rank7_0 (by decide) rfl rfl

def raw8 (i x : Nat) : Bool := ([[false, true], [true, false]][i]?.getD [])[x]?.getD false
def label8 (i : Nat) : Nat := [0, 1][i]?.getD 0
def limit8 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem report_8 : Inventory 2 1 0 2 raw8 label8 limit8 2 := by
  exact inventory 2 1 0 2 raw8 label8 limit8 2 rfl rfl rfl rfl
def rank8_0 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem route_8_0 : Sample 2 1 0 2 raw8 label8 limit8 0 rank8_0 := by
  exact sample report_8 0 rank8_0 (by decide) rfl rfl
def rank8_1 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem route_8_1 : Sample 2 1 0 2 raw8 label8 limit8 1 rank8_1 := by
  exact sample report_8 1 rank8_1 (by decide) rfl rfl

def raw9 (i x : Nat) : Bool := ([[true, false], [false, false]][i]?.getD [])[x]?.getD false
def label9 (i : Nat) : Nat := [0, 1][i]?.getD 0
def limit9 (i : Nat) : Nat := [0][i]?.getD 0
theorem report_9 : Inventory 2 5 1 1 raw9 label9 limit9 2 := by
  exact inventory 2 5 1 1 raw9 label9 limit9 2 rfl rfl rfl rfl
def rank9_0 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem route_9_0 : Sample 2 5 1 1 raw9 label9 limit9 0 rank9_0 := by
  exact sample report_9 0 rank9_0 (by decide) rfl rfl
def rank9_1 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem route_9_1 : Sample 2 5 1 1 raw9 label9 limit9 1 rank9_1 := by
  exact sample report_9 1 rank9_1 (by decide) rfl rfl

def raw10 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def label10 (i : Nat) : Nat := [0, 1, 3, 2][i]?.getD 0
def limit10 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem report_10 : Inventory 4 1 2 2 raw10 label10 limit10 8 := by
  exact inventory 4 1 2 2 raw10 label10 limit10 8 rfl rfl rfl rfl
def rank10_0 (i : Nat) : Nat := [1, 3, 0, 2][i]?.getD 0
theorem route_10_0 : Sample 4 1 2 2 raw10 label10 limit10 0 rank10_0 := by
  exact sample report_10 0 rank10_0 (by decide) rfl rfl
def rank10_4 (i : Nat) : Nat := [1, 2, 0, 3][i]?.getD 0
theorem route_10_4 : Sample 4 1 2 2 raw10 label10 limit10 4 rank10_4 := by
  exact sample report_10 4 rank10_4 (by decide) rfl rfl
def rank10_7 (i : Nat) : Nat := [0, 1, 3, 2][i]?.getD 0
theorem route_10_7 : Sample 4 1 2 2 raw10 label10 limit10 7 rank10_7 := by
  exact sample report_10 7 rank10_7 (by decide) rfl rfl

def raw11 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def label11 (i : Nat) : Nat := [3, 0, 1, 2][i]?.getD 0
def limit11 (i : Nat) : Nat := [1, 1, 0][i]?.getD 0
theorem report_11 : Inventory 4 1 1 3 raw11 label11 limit11 8 := by
  exact inventory 4 1 1 3 raw11 label11 limit11 8 rfl rfl rfl rfl
def rank11_0 (i : Nat) : Nat := [3, 2, 0, 1][i]?.getD 0
theorem route_11_0 : Sample 4 1 1 3 raw11 label11 limit11 0 rank11_0 := by
  exact sample report_11 0 rank11_0 (by decide) rfl rfl
def rank11_4 (i : Nat) : Nat := [2, 3, 0, 1][i]?.getD 0
theorem route_11_4 : Sample 4 1 1 3 raw11 label11 limit11 4 rank11_4 := by
  exact sample report_11 4 rank11_4 (by decide) rfl rfl
def rank11_7 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
theorem route_11_7 : Sample 4 1 1 3 raw11 label11 limit11 7 rank11_7 := by
  exact sample report_11 7 rank11_7 (by decide) rfl rfl

def raw12 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true], [true, false, true, false], [true, true, false, false]][i]?.getD [])[x]?.getD false
def label12 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5][i]?.getD 0
def limit12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0][i]?.getD 0
theorem report_12 : Inventory 4 2 0 6 raw12 label12 limit12 720 := by
  exact inventory 4 2 0 6 raw12 label12 limit12 720 rfl rfl rfl rfl
def rank12_0 (i : Nat) : Nat := [5, 4, 3, 2, 1, 0][i]?.getD 0
theorem route_12_0 : Sample 4 2 0 6 raw12 label12 limit12 0 rank12_0 := by
  exact sample report_12 0 rank12_0 (by decide) rfl rfl
def rank12_360 (i : Nat) : Nat := [4, 5, 3, 2, 1, 0][i]?.getD 0
theorem route_12_360 : Sample 4 2 0 6 raw12 label12 limit12 360 rank12_360 := by
  exact sample report_12 360 rank12_360 (by decide) rfl rfl
def rank12_719 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5][i]?.getD 0
theorem route_12_719 : Sample 4 2 0 6 raw12 label12 limit12 719 rank12_719 := by
  exact sample report_12 719 rank12_719 (by decide) rfl rfl
