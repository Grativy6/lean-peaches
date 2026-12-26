import Keep

/-! The number of declared views whose grant is forced by the other rows.
    The origin is included in this count and compared on the first n indices. -/
namespace Roof
open RunNames Retired CompleteTable Keep

abbrev Points := Nat → Seen
def somePoints (p : Points → Prop) := ∃ f, p f
def allPoints (p : Points → Prop) := ∀ f,p f
def flip (x : Seen) (i : Nat) : Seen := fun j => if j=i then !x j else x j
def half (x : Nat) := x/2
def special : Seen := Retired.singleton 0
def twoOn : Seen := firstTwo

def Dist : Nat → Seen → Seen → Nat :=
fun n x y => addN (gap n x y) (gap n y x)

def Spare : Nat → Rule → Seen → Prop :=
fun n f x => deny (CanChange n f x)

def Higher : Nat → Rule → Seen → Nat → Prop :=
fun n f x i => ltN (Height n f x) (Height n f (flip x i))

def Lower : Nat → Rule → Seen → Nat → Prop :=
fun n f x i => ltN (Height n f (flip x i)) (Height n f x)

def Bend : Nat → Rule → Seen → Prop :=
fun n f x => someN (fun i => someN (fun j => both (both (ltN i n) (ltN j n))
  (both (Higher n f x i) (Lower n f x j))))

def Distinct : Nat → Nat → Points → Prop :=
fun n k w => allN (fun i => allN (fun j => implies (ltN i k) (implies (ltN j k)
  (implies (eqB (sameView n (w i) (w j)) lit) (eqN i j)))))

def Witness : Nat → Rule → Nat → Points → Prop :=
fun n f k w => both (Distinct n k w)
  (allN (fun i => implies (ltN i k) (Spare n f (w i))))

def AtLeast : Nat → Rule → Nat → Prop :=
fun n f k => somePoints (fun w => Witness n f k w)

def HalfRule : Nat → Rule :=
fun n x => half (count n x)

def Exception : Nat → Rule :=
fun n => edited n (HalfRule n) special one

def EdgeLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => allN (fun i => implies (ltN i n)
    (either (eqN (Height n f (flip x i)) (successor (Height n f x)))
      (eqN (Height n f x) (successor (Height n f (flip x i))))))))))

def TurnLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => implies (different n x empty)
    (iffP (Spare n f x) (Bend n f x))))))

def SquareLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n) (implies (Higher n f x i)
      (implies (Lower n f x j)
        (both (eqN (Height n f (flip (flip x i) j)) (Height n f x))
              (Bend n f (flip (flip x i) j))))))))))))

def GapLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => implies (different n x empty)
    (implies (Spare n f x) (AtLeast n f n))))))

def CeilingLaw : Prop :=
allN (fun n => both (Allowed n (HalfRule n))
  (allSeen (fun x => implies (different n x empty) (CanChange n (HalfRule n) x))))

def SharpLaw : Prop :=
allN (fun n => implies (leN two n)
  (both (Allowed n (Exception n))
    (both (Spare n (Exception n) twoOn)
      (both (AtLeast n (Exception n) n)
            (deny (AtLeast n (Exception n) (successor n)))))))

def DeskLaw : Prop :=
both (AtLeast five (Exception five) five)
     (deny (AtLeast five (Exception five) six))

private theorem self (n : Nat) (x : Seen) : sameView n x x = true := by
  have e : gap n x x = 0 := by
    unfold gap
    induction n with
    | zero => rfl
    | succ n ih => rw [count,ih];simp
  simp [sameView,e]

private theorem zeros {n : Nat} {x y : Seen} (h : sameView n x y = true) :
    gap n x y=0 ∧ gap n y x=0 := by
  unfold sameView at h
  have e := of_decide_eq_true h
  omega

private theorem stable {n : Nat} {a : Rule} (h : Allowed n a) {x y : Seen}
    (p : sameView n x y=true) : a x=a y := by
  have d := ((rule_law n a).mp h).2
  have u := d x y
  have v := d y x
  obtain ⟨k,l⟩ := zeros p
  unfold leN addN at u v
  omega

private theorem count_le (n : Nat) (x : Seen) : count n x≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count];split <;> omega

private theorem income {n : Nat} {a : Rule} (h : Allowed n a) (x : Seen) : a x≤count n x := by
  obtain ⟨b,t⟩ := h
  have k : a x+b x=count n x := t.1 x
  omega

private theorem distance (n : Nat) (x y : Seen) : count n x + gap n y x = count n y + gap n x y := by
  unfold gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,count,count]
    cases u : x n <;> cases v : y n <;> simp [u,v] at * <;> omega

private theorem edit {n : Nat} {a : Rule} {x : Seen} {v : Nat}
    (h : Allowed n a) (root : different n x empty)
    (ok : ∀y, different n x y → v ≤ a y + gap n x y ∧ a y ≤ v + gap n y x) :
    Allowed n (edited n a x v) := by
  obtain ⟨base,d⟩ := (rule_law n a).mp h
  apply (rule_law _ _).mpr
  refine ⟨?_,?_⟩
  · unfold edited
    rw [show sameView n x empty=false from root]
    exact base
  intro y z
  unfold leN addN edited
  cases b : sameView n x y <;> cases c : sameView n x z
  · exact d _ _
  · have e := (ok y b).2
    have k : gap n y x ≤ gap n y z + gap n z x := triangle_law _ _ _ _
    have u := zeros c
    simp;omega
  · have e := (ok z c).1
    have k : gap n x z ≤ gap n x y + gap n y z := triangle_law _ _ _ _
    have u := zeros b
    simp;omega
  · simp

private theorem self_dist (n : Nat) (x : Seen) : Dist n x x = 0 := by
  exact of_decide_eq_true (self _ _)

private theorem dist_step (n : Nat) (x y : Seen) :
    Dist (n+1) x y = Dist n x y + (if x n = y n then 0 else 1) := by
  unfold Dist addN gap
  rw [count,count]
  cases x n <;> cases y n <;> simp <;> omega

private theorem point (n : Nat) (x y : Seen) :
    Dist n x y = 0 ↔ ∀ i,i<n → x i=y i := by
  induction n with
  | zero => exact ⟨fun _ _ k => (Nat.not_lt_zero _ k).elim,fun _ => rfl⟩
  | succ n ih =>
    rw [dist_step]
    constructor
    · intro e i h
      have k := ih.mp (by split at e <;> omega)
      by_cases z : i=n
      · subst i
        split at e
        · assumption
        · omega
      · exact k _ (by omega)
    · intro e
      rw [ih.mpr (fun i h => e _ (by omega)),e n (by omega)]
      simp

private theorem diff {n : Nat} {x y : Seen} : different n x y ↔ Dist n x y ≠ 0 := by
  change decide (Dist n x y=0)=false ↔ _
  simp

private theorem exact_point {n : Nat} {x y : Seen} :
    sameView n x y = true ↔ ∀ i,i<n → x i=y i := by
  change decide (Dist n x y=0)=true ↔ _
  rw [decide_eq_true_eq]
  exact point n x y

private theorem tick (x : Seen) (i : Nat) : flip x i i = !x i := by simp [flip]
private theorem miss (x : Seen) {i j : Nat} (h : j≠i) : flip x i j = x j := by simp [flip,h]

private theorem one_step (n : Nat) (x y : Seen) (i : Nat) (h : i<n) (d : x i≠y i) :
    Dist n x y = Dist n (flip x i) y + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dist_step,dist_step]
    by_cases e : i=n
    · subst i
      have same : Dist n (flip x n) y=Dist n x y := by
        clear h d ih
        have aux (m : Nat) (l : m≤n) : Dist m (flip x n) y=Dist m x y := by
          induction m with
          | zero => rfl
          | succ m t => rw [dist_step,dist_step,miss _ (by omega),t (by omega)]
        exact aux n (Nat.le_refl _)
      have t : flip x n n=y n := by rw [tick];cases a : x n <;> cases b : y n <;> first | rfl | (rw [a,b] at d;contradiction)
      simp [t,same,d]
    · rw [miss _ (show n≠i by omega),ih (by omega)]
      omega

private theorem along (n : Nat) (x : Seen) (i : Nat) (h : i<n) :
    Dist n (flip x i) x = 1 := by
  have e := one_step n (flip x i) x i h (by rw [tick];cases x i <;> decide)
  have w : flip (flip x i) i=x := by funext k;by_cases t : k=i <;> simp [flip,t]
  rw [w,self_dist] at e
  exact e

private theorem facts {n : Nat} {f : Rule} (ok : Allowed n f) (x y : Seen) :
    Height n f x ≤ Height n f y + Dist n x y ∧
    Height n f y ≤ Height n f x + Dist n x y ∧
    (Height n f x = Height n f y + Dist n x y ↔ f x = f y + gap n x y) ∧
    (Height n f y = Height n f x + Dist n x y ↔ f y = f x + gap n y x) := by
  have l := count_le n x
  have r := count_le n y
  have e := distance n x y
  have h := ((rule_law _ _).mp ok).2
  have u : f x ≤ f y + gap n x y := h x y
  have v : f y ≤ f x + gap n y x := h y x
  unfold Height Dist addN double subN
  omega

private theorem level {n : Nat} {f : Rule} (ok : Allowed n f) {x y : Seen}
    (e : ∀i,i<n → x i=y i) : Height n f x=Height n f y := by
  have z := (point _ _ _).mpr e
  have := facts ok x y
  omega

theorem edge_law : EdgeLaw := by
  intro n f ok x i hi
  have z := along _ x i hi
  have e := distance n (flip x i) x
  have l := count_le n (flip x i)
  have r := count_le n x
  have k := facts ok (flip x i) x
  unfold either eqN successor Height addN double subN
  unfold Height Dist addN double subN at k
  unfold Dist addN at z
  omega

private theorem witness {n : Nat} {x y : Seen} (p : different n x y) :
    ∃ i, i<n ∧ x i≠y i := by
  apply Classical.byContradiction
  intro no
  apply diff.mp p
  exact (point _ _ _).mpr (fun i h => by
    by_cases e : x i=y i
    · exact e
    · exact (no ⟨i,h,e⟩).elim)

private theorem up_edit {n : Nat} {f : Rule} {x : Seen} (ok : Allowed n f)
    (root : different n x empty)
    (low : ∀ i,i<n → Higher n f x i) : Allowed n (edited n f x (f x+1)) := by
  apply edit ok root
  intro y p
  obtain ⟨i,h,e⟩ := witness p
  have k := one_step n x y i h e
  have a : Height n f x < Height n f (flip x i) := low i h
  have v := facts ok (flip x i) y
  have u := facts ok x y
  have d := ((rule_law _ _).mp ok).2
  have w : f x ≤ f y + gap n x y := d x y
  exact ⟨by omega,by have l : f y ≤ f x+gap n y x := d y x;omega⟩

private theorem down_edit {n : Nat} {f : Rule} {x : Seen} (ok : Allowed n f)
    (root : different n x empty)
    (high : ∀ i,i<n → Lower n f x i) :
    0 < f x ∧ Allowed n (edited n f x (f x-1)) := by
  have strict (y : Seen) (p : different n x y) : f y < f x + gap n y x := by
    obtain ⟨i,h,e⟩ := witness p
    have k := one_step n x y i h e
    have a : Height n f (flip x i)<Height n f x := high i h
    have v := facts ok (flip x i) y
    have u := facts ok x y
    have w : f y ≤ f x + gap n y x := ((rule_law _ _).mp ok).2 y x
    omega
  have e := strict empty root
  have z : gap n empty x=0 := by
    have base (m : Nat) : gap m empty x=0 := by
      unfold gap
      induction m with
      | zero => rfl
      | succ m ih => rw [count,ih];rfl
    exact base n
  refine ⟨by omega,edit ok root ?_⟩
  intro y p
  have d : f x ≤ f y + gap n x y := ((rule_law _ _).mp ok).2 x y
  have u := strict y p
  omega

private theorem bent {n : Nat} {f : Rule} {x : Seen} (_ok : Allowed n f)
    (p : Bend n f x) : Spare n f x := by
  obtain ⟨i,j,⟨hi,hj⟩,up,down⟩ := p
  rintro ⟨g,h,ne,same⟩
  have away (k : Nat) (e : k<n) : Height n g (flip x k)=Height n f (flip x k) := by
    have w : different n x (flip x k) := by
      apply diff.mpr
      intro u
      have t := (point _ _ _).mp u k e
      rw [tick] at t
      cases r : x k <;> simp [r] at t
    unfold Height
    rw [show g (flip x k) = f (flip x k) from same _ w]
  have a := edge_law n g h x i hi
  have b := edge_law n g h x j hj
  rw [away i hi] at a
  rw [away j hj] at b
  unfold Higher ltN at up
  unfold Lower ltN at down
  unfold either eqN successor at a b
  have eq : Height n g x = Height n f x := by omega
  exact ne (by unfold Height addN subN double at eq;omega)

private theorem polarity {n : Nat} {f : Rule} (ok : Allowed n f)
    (x : Seen) (i : Nat) (b : i<n) : Higher n f x i ∨ Lower n f x i := by
  have e := edge_law n f ok x i b
  unfold either eqN successor at e
  unfold Higher Lower ltN
  omega

theorem turn_law : TurnLaw := by
  intro n f ok x root
  refine ⟨?_,bent ok⟩
  intro spare
  apply Classical.byContradiction
  intro no
  by_cases up : ∃i,i<n ∧ Higher n f x i
  · obtain ⟨i,b,h⟩ := up
    have low (j : Nat) (c : j<n) : Higher n f x j := by
      exact (polarity ok x j c).resolve_right (fun y => no ⟨i,j,⟨b,c⟩,h,y⟩)
    exact spare ((unit_law _ _ ok _).mpr ⟨_,.inr rfl,up_edit ok root low⟩)
  · have high (j : Nat) (c : j<n) : Lower n f x j :=
      (polarity ok x j c).resolve_left (fun h => up ⟨j,c,h⟩)
    obtain ⟨p,a⟩ := down_edit ok root high
    exact spare ((unit_law _ _ ok _).mpr ⟨_,.inl (by unfold eqN successor;omega),a⟩)

private theorem across {n i j : Nat} {x : Seen} {f : Rule} (ok : Allowed n f)
    (hi : i<n) (hj : j<n) (up : Higher n f x i) (down : Lower n f x j) :
    Height n f (flip (flip x i) j) = Height n f x ∧ Bend n f (flip (flip x i) j) := by
  let y := flip (flip x i) j
  have ui : Height n f (flip y j)=Height n f (flip x i) := by
    apply level ok
    intro t _
    unfold y
    by_cases m : t=j
    · subst t
      rw [tick,tick,Bool.not_not]
    · rw [miss _ m,miss _ m]
  have lj : Height n f (flip y i)=Height n f (flip x j) := by
    apply level ok
    intro t _
    unfold y
    unfold flip
    split <;> split <;> simp_all
  unfold Higher ltN at up
  unfold Lower ltN at down
  have a := edge_law n f ok y i hi
  have b := edge_law n f ok y j hj
  unfold either eqN successor at a b
  have eq : Height n f y=Height n f x := by omega
  exact ⟨eq,j,i,⟨hj,hi⟩,show Height n f y < Height n f (flip y j) by omega,
    show Height n f (flip y i) < Height n f y by omega⟩

theorem square_law : SquareLaw := by
  intro n f ok x i j hi hj a b
  have u := across ok hi hj a b
  exact ⟨u.1,u.2⟩

private theorem other_way {n i j : Nat} {x : Seen} {f : Rule} (ok : Allowed n f)
    (hi : i<n) (hj : j<n) (up : Higher n f x i) (down : Lower n f x j) :
    Bend n f (flip (flip x j) i) := by
  have eq : flip (flip x j) i=flip (flip x i) j := by
    funext t
    unfold flip
    split <;> split <;> rfl
  rw [eq]
  exact (across ok hi hj up down).2

private theorem fan {n : Nat} {x : Seen} {f : Rule} (ok : Allowed n f) (turn : Bend n f x) :
    AtLeast n f n := by
  obtain ⟨i,j,⟨hi,hj⟩,up,down⟩ := turn
  let mate := fun k => if Height n f x < Height n f (flip x k) then j else i
  let w := fun k => if k=i then x else flip (flip x k) (mate k)
  have data (k : Nat) (b : k<n) :
      mate k ≠ k ∧ (mate k = i ∨ mate k=j) ∧ Bend n f (flip (flip x k) (mate k)) := by
    unfold mate
    split
    · next a =>
      have diff : j ≠ k := by
        intro eq
        subst k
        exact (Nat.lt_asymm a down)
      exact ⟨diff,.inr rfl,(across ok b hj a down).2⟩
    · next a =>
      have d := (polarity ok x k b).resolve_left a
      have diff : i ≠ k := by
        intro eq
        subst k
        exact a up
      exact ⟨diff,.inl rfl,other_way ok hi b up d⟩
  have moved (k : Nat) (b : k<n) (neq : k≠i) : w k k ≠ x k := by
    have r : k≠mate k := Ne.symm (data k b).1
    unfold w
    simp [flip,r,neq]
  have outside (k l : Nat) (u : k≠l) (m : k≠mate l) : w l k = x k := by
    unfold w
    split
    · rfl
    · rw [miss _ m,miss _ u]
  refine ⟨w,?_,?_⟩
  · intro k l bk bl equal
    have atEach := (exact_point.mp equal)
    by_cases u : k=l
    · exact u
    by_cases v : k=i
    · have t := atEach l bl
      have w0 : w k=x := by simp [w,v]
      rw [w0] at t
      exact (moved l bl (by omega) t.symm).elim
    by_cases m : k=mate l
    · have t := atEach l bl
      have a := (data k bk).2.1
      have d := (data l bl).2.1
      have li : l ≠ i := by
        intro e
        have w0 : w l=x := by simp [w,e]
        have c := atEach k bk
        rw [w0] at c
        exact moved k bk v c
      rw [outside l k (Ne.symm u) (by omega)] at t
      exact (moved l bl li t.symm).elim
    · have t := atEach k bk
      rw [outside _ _ u m] at t
      exact (moved k bk v t).elim
  · intro k bk
    apply bent ok
    unfold w
    split
    · exact ⟨i,j,⟨hi,hj⟩,up,down⟩
    · exact (data _ bk).2.2

theorem gap_law : GapLaw := by
  intro n f ok x root omitted
  exact fan ok ((turn_law n f ok x root).mp omitted)

private theorem half_ok (n : Nat) : Allowed n (HalfRule n) := by
  apply (extension_law n _).mpr
  constructor
  · have z : count n empty = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [count,ih];rfl
    unfold eqN HalfRule
    rw [z]
    rfl
  · intro x y p
    have m : count n x≤count n y := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        have u := ih (fun t b => p t (Nat.lt_succ_of_lt b))
        have w : x n=true → y n=true := p n (Nat.lt_succ_self n)
        rw [count,count]
        cases a : x n <;> cases b : y n <;> simp [a,b] at * <;> omega
    unfold both leN addN HalfRule half
    omega

private theorem band (n : Nat) (x : Seen) :
    Height n (HalfRule n) x ≤ n ∧ n ≤ Height n (HalfRule n) x + 1 := by
  have := count_le n x
  unfold Height addN double subN HalfRule half
  omega

private theorem no_turn {n : Nat} {x : Seen} {f : Rule}
    (all : ∀i, i<n → Height n f (flip x i) ≤ n ∧ n ≤ Height n f (flip x i)+1) :
    ¬Bend n f x := by
  rintro ⟨i,j,⟨hi,hj⟩,u,l⟩
  have a := all i hi
  have b := all j hj
  unfold Higher ltN at u
  unfold Lower ltN at l
  omega

theorem ceiling_law : CeilingLaw := by
  intro n
  refine ⟨half_ok n,?_⟩
  intro x root
  apply Classical.byContradiction
  intro h
  exact no_turn (fun _ _ => band n _) ((turn_law _ _ (half_ok n) x root).mp h)

private theorem one_count (i n : Nat) (b : i<n) : count n (Retired.singleton i) = 1 := by
  have aux (k : Nat) (l : k≤i) : count k (Retired.singleton i)=0 := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [count,ih (by omega)]
      simp [Retired.singleton,show j≠i by omega]
  induction n with
  | zero => omega
  | succ k ih =>
    rw [count]
    by_cases u : i=k
    · rw [aux k (by omega)]
      simp [Retired.singleton,u]
    · rw [ih (by omega)]
      simp [Retired.singleton,Ne.symm u]

private theorem dot {n : Nat} (hn : 2≤n) :
    different n special empty ∧ Height n (HalfRule n) special+1=n := by
  constructor
  · cases t : sameView n special empty
    · exact t
    · have e : true = false := exact_point.mp t 0 (by omega)
      cases e
  · have s : count n special=1 := one_count 0 n (by omega)
    unfold Height addN subN double HalfRule half
    rw [s]
    omega

private theorem special_ok {n : Nat} (hn : 2 ≤ n) : Allowed n (Exception n) := by
  obtain ⟨b,h⟩ := dot hn
  have up (i : Nat) (k : i<n) : Higher n (HalfRule n) special i := by
    have a := band n (flip special i)
    have e := edge_law _ _ (half_ok n) special i k
    unfold either eqN successor at e
    unfold Higher ltN
    omega
  have q := up_edit (half_ok n) b up
  have r : HalfRule n special + 1=1 := by
    unfold HalfRule
    rw [show count n special=1 from one_count 0 n (by omega)]
    rfl
  rw [r] at q
  exact q

private theorem color_normal {n : Nat} {x : Seen} (h : different n special x) :
    Height n (Exception n) x=Height n (HalfRule n) x := by
  change sameView n special x=false at h
  simp [Height,Exception,edited,h]

private theorem exception_cover {n : Nat} (hn : 2≤n) (x : Seen) (e : Spare n (Exception n) x) :
    ∃i, i<n ∧ sameView n x (flip special i)=true := by
  cases p : sameView n x empty
  case true =>
    refine ⟨0,by omega,exact_point.mpr ?_⟩
    intro i hi
    rw [exact_point.mp p i hi]
    by_cases t : i=0 <;> simp [flip,special,Retired.singleton,t,empty]
  case false =>
    have b := (turn_law _ _ (special_ok hn) x p).mp e
    apply Classical.byContradiction
    intro no
    apply no_turn _ b
    intro i hi
    have t : different n special (flip x i) := by
      cases q : sameView n special (flip x i)
      · exact q
      · apply False.elim
        apply no
        refine ⟨i,hi,exact_point.mpr ?_⟩
        intro j hj
        have u := exact_point.mp q j hj
        by_cases w : j=i
        · subst j
          rw [tick,u,tick,Bool.not_not]
        · rw [miss _ w,u,miss _ w]
    rw [color_normal t]
    exact band _ _

private theorem off_top {n : Nat} (hn : 2≤n) :
    different n twoOn empty ∧ Spare n (Exception n) twoOn := by
  have pos : 0<n := by omega
  have second : 1<n := by omega
  have a : count n twoOn=2 := by
    have b : count (1+1) twoOn=2 := rfl
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases z : k=1
      · subst k
        exact b
      · rw [count,ih (by omega) (by omega) (by omega)]
        simp [twoOn,firstTwo,show ¬k<2 by omega]
  have dist : different n special twoOn := by
    cases p : sameView n special twoOn
    · exact p
    · have bad : false=true := exact_point.mp p 1 second
      cases bad
  have e : Height n (Exception n) twoOn=n := by
    rw [color_normal dist]
    unfold Height addN subN double HalfRule half
    rw [a]
    omega
  have plus : Height n (Exception n) (flip twoOn 1)=n+1 := by
    have v : flip twoOn 1=special := by
      funext t
      by_cases i : t=0
      · subst t;rfl
      by_cases j : t=1
      · subst t;rfl
      simp [twoOn,firstTwo,flip,special,Retired.singleton,i,j,show ¬t<2 by omega]
    rw [v]
    have g : count n special=1 := one_count 0 n pos
    have u : Exception n special=1 := by simp [Exception,edited,self,one]
    unfold Height addN subN double
    rw [g,u];omega
  have minus : Height n (Exception n) (flip twoOn 0)+1=n := by
    have v : flip twoOn 0=Retired.singleton 1 := by
      funext t
      by_cases i : t=0
      · subst t;rfl
      by_cases j : t=1
      · subst t;rfl
      simp [twoOn,firstTwo,flip,Retired.singleton,i,j,show ¬t<2 by omega]
    have diff' : different n special (Retired.singleton 1) := by
      cases p : sameView n special (Retired.singleton 1)
      · exact p
      · have bad : true=false := exact_point.mp p 0 pos
        cases bad
    rw [v,color_normal diff']
    unfold Height addN subN double HalfRule half
    rw [one_count _ _ second];omega
  constructor
  · cases p : sameView n twoOn empty
    · exact p
    · have bad : true=false := exact_point.mp p 0 pos
      cases bad
  · exact bent (special_ok hn)
      ⟨1,0,⟨second,pos⟩,by unfold Higher ltN;omega,by unfold Lower ltN;omega⟩

theorem sharp_law : SharpLaw := by
  intro n hn
  have ok := special_ok (show 2≤n from hn)
  obtain ⟨p,h⟩ := off_top (show 2≤n from hn)
  refine ⟨ok,h,gap_law n _ ok _ p h,?_⟩
  rintro ⟨w,dis,ex⟩
  let r := fun i => if b : i<successor n then
    Classical.choose (exception_cover hn _ (ex i b)) else 0
  have spec (i : Nat) (b : i<successor n) :
      r i<n ∧ sameView n (w i) (flip special (r i))=true := by
    unfold r
    rw [dite_eq_left b]
    exact Classical.choose_spec (exception_cover hn _ (ex i b))
  have inj : Separate (successor n) r := by
    intro i j a b e
    apply dis i j a b
    apply exact_point.mpr
    intro k l
    have eq := (spec i a).2
    rw [show r i=r j from e] at eq
    exact (exact_point.mp eq k l).trans (exact_point.mp (spec j b).2 k l).symm
  exact Nat.not_succ_le_self n ((capacity_law _ _).mp
    ⟨r, fun i h => (spec i h).1,(label_law _ _).mpr inj⟩)

theorem desk_law : DeskLaw := by
  exact (sharp_law five (show 2≤5 by decide)).2.2

end Roof
