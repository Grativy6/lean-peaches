import BeforeGroups

/-! A repeated specialist can multiply the number of indispensable rules.
    Rank the full list or only the rules a particular order misses. -/
namespace RuleBook
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups

def scan (a : Nat) (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => a
  | n+1 => f n (scan a f n)

abbrev Family := Mark → Prop
abbrev Labeling := Nat → Mark → Prop
def eachFamily (p : Family → Prop) := ∀ f,p f
def eachLabeling (p : Labeling → Prop) := ∀ h,p h

def Choices : Nat → Nat → Menu → View → Prop :=
fun n m d w => allN (fun b => implies (ltN b n)
  (both (ltN (w b) m) (eqB (d b (w b)) lit)))

def Volume : Nat → Nat → Menu → Nat :=
fun n m d => scan one (fun b z => times z (size m (d b))) n

def Serial : Nat → Nat → Menu → View → Nat :=
fun n m d w => scan zero (fun b z =>
  addN (times z (size m (d b))) (size (w b) (d b))) n

def Copies : Nat → Nat → View → Menu :=
fun t k p i x => andB (notB (sameN i zero))
  (Specialists t k (p (minus i one)) x)

def Blocks : View → Mark → Menu :=
fun p a b j => andB (sameN (p j) b) (a j)

def Hits : Nat → Nat → View → Mark → Prop :=
fun n m p s => allN (fun b => implies (ltN b n)
  (someN (fun j => both (ltN j m)
    (both (eqN (p j) b) (eqB (s (successor j)) lit)))))

def Single : Nat → View → Mark → Prop :=
fun m p s => allN (fun j => allN (fun h =>
  implies (ltN j m) (implies (ltN h m) (implies (eqN (p j) (p h))
    (implies (eqB (s (successor j)) lit)
      (implies (eqB (s (successor h)) lit) (eqN j h)))))))

def Line : Nat → Nat → Nat → View → Family :=
fun t k m p s => PrimeGroup t k (successor m) (Copies t k p) FirstOnly zero s

def Allowed : Nat → Nat → Nat → View → Mark → Family :=
fun t k m p a s => both (Line t k m p s)
  (allN (fun j => implies (ltN j m)
   (implies (eqB (s (successor j)) lit) (eqB (a j) lit))))

def Shows : Nat → View → View → Mark → Prop :=
fun m p w s => both (eqB (s zero) off)
  (allN (fun j => implies (ltN j m)
    (iffP (eqB (s (successor j)) lit) (eqN (w (p j)) j))))

def Page : Nat → Nat → View → Mark → Labeling :=
fun n m p a z s => someMap (fun w =>
  both (Choices n m (Blocks p a) w)
    (both (eqN (Serial n m (Blocks p a) w) z) (Shows m p w s)))

def EqualOn : Nat → Mark → Mark → Prop :=
fun m s u => allN (fun j => implies (ltN j m) (eqB (s j) (u j)))

def Lists : Nat → Nat → Family → Prop :=
fun m q f => someMenu (fun v => eachMark (fun s =>
  implies (f s) (someN (fun j => both (ltN j q) (EqualOn m s (v j))))))

def Indexed : Nat → Nat → Family → Labeling → Prop :=
fun m q f page =>
  both (allN (fun z => eachMark (fun s => implies (page z s) (both (ltN z q) (f s)))))
   (both (allN (fun z => implies (ltN z q) (someRead (fun s => page z s))))
    (both (eachMark (fun s => implies (f s) (someN (fun z => page z s))))
     (allN (fun z => allN (fun y => eachMark (fun s => eachMark (fun u =>
       implies (page z s) (implies (page y u) (iffP (eqN z y) (EqualOn m s u))))))))))

def Total : Nat → Nat → View → Mark → Nat :=
fun n m p a => Volume n m (Blocks p a)

def AllRows : Mark :=
fun _ => lit

def Late : View → Mark :=
fun r j => notB (lower (r (successor j)) (r zero))

def Missed : Nat → Nat → Nat → View → View → Family :=
fun t k m p r s => both (Line t k m p s)
  (deny (EarlierOne (successor m) r zero s))

def Cleared : Nat → Nat → View → View → Prop :=
fun n m p r => someN (fun b => both (ltN b n)
  (allN (fun j => implies (ltN j m)
   (implies (eqN (p j) b) (ltN (r (successor j)) (r zero))))))

def Twins : Nat → View :=
fun n j => choose (lower j n) j (minus j n)

def DigitLaw : Prop :=
allN (fun m => eachMark (fun s => allN (fun i =>
  implies (ltN i (size m s))
    (someN (fun x => both (ltN x m) (both (eqB (s x) lit) (eqN (size x s) i)))))))

def RangeLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w =>
  implies (Choices n m d w) (ltN (Serial n m d w) (Volume n m d))))))

def UniqueLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Choices n m d w) (implies (Choices n m d v)
   (iffP (eqN (Serial n m d w) (Serial n m d v))
     (allN (fun b => implies (ltN b n) (eqN (w b) (v b)))))))))))

def FillLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allN (fun z =>
  implies (ltN z (Volume n m d))
   (someMap (fun w => both (Choices n m d w) (eqN (Serial n m d w) z)))))))

def FocusLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p =>
  Focus t k (successor m) (Copies t k p) FirstOnly zero))))

def MeetLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun s =>
  implies (Fits m (Ways t k) p) (implies (eqB (s zero) off)
    (iffP (Required t k (successor m) (Copies t k p) FirstOnly zero s)
      (Hits (Ways t k) m p s))))))))

def SingleLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun s =>
  implies (Fits m (Ways t k) p)
    (iffP (Line t k m p s)
      (both (eqB (s zero) off) (both (Hits (Ways t k) m p s) (Single m p s)))))))))

def ChoiceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun a => eachMark (fun s =>
  implies (Fits m (Ways t k) p)
    (iffP (Allowed t k m p a s)
      (someMap (fun w => both (Choices (Ways t k) m (Blocks p a) w) (Shows m p w s))))))))))

def IndexLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun a =>
  implies (Fits m (Ways t k) p)
    (Indexed (successor m) (Total (Ways t k) m p a)
      (Allowed t k m p a) (Page (Ways t k) m p a)))))))

def SpaceLaw : Prop :=
allN (fun m => allN (fun q => eachFamily (fun f => eachLabeling (fun page => allN (fun h =>
  implies (Indexed m q f page)
    (iffP (Lists m h f) (leN q h)))))))

def PriceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allN (fun h =>
  implies (Fits m (Ways t k) p)
    (iffP (Lists (successor m) h (Line t k m p))
      (leN (Total (Ways t k) m p AllRows) h)))))))

def MissingLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allMap (fun r =>
  implies (Fits m (Ways t k) p)
    (Indexed (successor m) (Total (Ways t k) m p (Late r))
      (Missed t k m p r) (Page (Ways t k) m p (Late r))))))))

def TallyLaw : Prop :=
allN (fun n => allN (fun m => allMap (fun p => allMap (fun r =>
  iffP (eqN (Total n m p (Late r)) zero) (Cleared n m p r)))))

def DecisionLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allMap (fun r =>
  implies (Fits m (Ways t k) p) (implies (Order (successor m) r)
    (iffP (Ends t k (successor m) (Copies t k p) r FirstOnly)
      (eqN (Total (Ways t k) m p (Late r)) zero))))))))

def ChallengeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allN (fun z => eachMark (fun s =>
  implies (Fits m (Ways t k) p)
   (implies (Page (Ways t k) m p AllRows z s)
    (both (Order (successor m) (Avoid (successor m) FirstOnly zero s))
     (both (deny (Ends t k (successor m) (Copies t k p) (Avoid (successor m) FirstOnly zero s) FirstOnly))
      (eachMark (fun u => implies (Line t k m p u)
       (iffP (deny (EarlierOne (successor m) (Avoid (successor m) FirstOnly zero s) zero u))
         (EqualOn (successor m) s u)))))))))))))

def TwinLaw : Prop :=
allN (fun n =>
  both (Fits (addN n n) n (Twins n))
    (eqN (Total n (addN n n) (Twins n) AllRows) (power n)))

def DoubleLaw : Prop :=
allN (fun t => allN (fun k => allN (fun h =>
  iffP (Lists (successor (addN (Ways t k) (Ways t k))) h
      (Line t k (addN (Ways t k) (Ways t k)) (Twins (Ways t k))))
    (leN (power (Ways t k)) h))))

def SeventeenLaw : Prop :=
allN (fun h =>
  iffP (Lists (successor (times seventeen (power four))) h
       (Line seventeen two (times seventeen (power four)) (Twins (times seventeen (power three)))))
    (leN (power (times seventeen (power three))) h))

private theorem size_mono (s : Mark) {i j : Nat} (l : i≤j) : size i s≤size j s := by
  induction j with
  | zero => have e : i=0 := by omega
            subst i;exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i;exact Nat.le_refl _
    · rw [size];exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem strict_size {s : Mark} {i m : Nat} (l : i<m) (p : s i=true) :
    size i s<size m s := by
  have a := size_mono s l
  rw [size,p] at a;exact a

theorem digit_law : DigitLaw := by
  intro m s i
  change i<size m s → _
  induction m with
  | zero => simp [size]
  | succ m ih =>
    intro l
    by_cases u : i<size m s
    · obtain ⟨x,hx,h⟩ := ih u
      exact ⟨x,Nat.lt_succ_of_lt hx,h⟩
    · rw [size] at l
      cases v : s m <;> simp [v] at l
      · omega
      · exact ⟨m,Nat.lt_succ_self _,v,show size m s=i by omega⟩

private theorem step_vol (n m : Nat) (d : Menu) :
    Volume (n+1) m d=Volume n m d*size m (d n) := rfl

private theorem step_id (n m : Nat) (d : Menu) (w : View) :
    Serial (n+1) m d w=Serial n m d w*size m (d n)+size (w n) (d n) := rfl

private theorem bounded {a b c d : Nat} (l : a<b) (h : d<c) : a*c+d<b*c := by
  have u := Nat.mul_le_mul_right c l
  rw [Nat.succ_mul] at u
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) u

private theorem shorter {n m : Nat} {d : Menu} {w : View} (h : Choices (n+1) m d w) :
    Choices n m d w := fun b l => h b (Nat.lt_succ_of_lt l)

theorem range_law : RangeLaw := by
  intro n m d w ok
  change Serial n m d w<Volume n m d
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [step_vol,step_id]
    obtain ⟨l,v⟩ := ok n (Nat.lt_succ_self _)
    exact bounded (ih (shorter ok)) (strict_size l v)

private theorem same_digits (n m : Nat) (d : Menu) (w v : View)
    (e : ∀b,b<n → w b=v b) : Serial n m d w=Serial n m d v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step_id,step_id,ih (fun i l => e i (Nat.lt_succ_of_lt l)),e n (Nat.lt_succ_self _)]

theorem unique_law : UniqueLaw := by
  intro n m d w v a b
  refine ⟨?_,fun e => same_digits _ _ _ _ _ e⟩
  change Serial n m d w=Serial n m d v → ∀i,i<n → w i=v i
  induction n with
  | zero => intro _ i l;omega
  | succ n ih =>
    intro e i l
    rw [step_id,step_id] at e
    obtain ⟨lw,yw⟩ := a n (Nat.lt_succ_self _)
    obtain ⟨lv,yv⟩ := b n (Nat.lt_succ_self _)
    have x : Serial n m d w=Serial n m d v := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        intro y
        have h := bounded y (strict_size lv yv)
        omega
      · apply Nat.le_of_not_lt
        intro y
        have h := bounded y (strict_size lw yw)
        omega
    by_cases small : i<n
    · exact ih (shorter a) (shorter b) x i small
    · have z : i=n := by omega
      subst i;rw [x] at e
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        intro y
        have h := strict_size y yv
        omega
      · apply Nat.le_of_not_lt
        intro y
        have h := strict_size y yw
        omega

theorem fill_law : FillLaw := by
  intro n m d z l
  change z<Volume n m d at l
  induction n generalizing z with
  | zero =>
    change z<1 at l
    exact ⟨fun _ => 0,fun b y => False.elim (Nat.not_lt_zero _ y),show 0=z by omega⟩
  | succ n ih =>
    rw [step_vol] at l
    have pos : 0<size m (d n) := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.mul_zero] at l;omega)
    obtain ⟨w,ok,e⟩ := ih (z/size m (d n)) ((Nat.div_lt_iff_lt_mul pos).mpr l)
    obtain ⟨j,hj,y,r⟩ := digit_law m (d n) _ (Nat.mod_lt z pos)
    let u : View := fun b => if b=n then j else w b
    have old : ∀b,b<n → u b=w b := fun b h => ite_eq_right (Nat.ne_of_lt h)
    have last : u n=j := ite_eq_left rfl
    refine ⟨u,?_,?_⟩
    · intro i hi
      by_cases eq : i=n
      · subst i;rw [last];exact ⟨hj,y⟩
      · change i<n+1 at hi
        have h : i<n := by omega
        rw [old i h];exact ok _ h
    · change Serial _ _ _ _=z
      change Serial n m d w=_ at e
      change size j (d n)=_ at r
      rw [step_id,same_digits n m d u w old,e,last,r,Nat.mul_comm]
      exact Nat.div_add_mod _ _


private theorem broad (t k : Nat) (p : View) (a : Mark) :
    Accept t (Copies t k p) 0 a := by
  intro x _ _
  simp [eqB,lit,Support,Copies,andB,notB,zero,sameN]

private theorem copy_ok (t k j : Nat) (p : View) (a : Mark) :
    Accept t (Copies t k p) (j+1) a ↔ Accept t (Specialists t k) (p j) a := by
  unfold Accept EveryQuote.Sub Support
  simp [Copies,zero,one,minus,sameN,andB,notB]

private theorem sole {t k m : Nat} {a : Mark} (p : View) (l : size t a≤k) :
    Alone t k (m+1) (Copies t k p) FirstOnly 0 a := by
  refine ⟨l,broad _ _ _ _,?_⟩
  intro j _ ne _
  have diff : j≠0 := Ne.symm ne
  simp [FirstOnly,zero,sameN,eqB,off,diff]

theorem focus_law : FocusLaw := by
  intro t k m p
  refine ⟨⟨?_,?_⟩,Nat.zero_lt_succ _,rfl⟩
  · intro a _ _
    exact ⟨0,Nat.zero_lt_succ _,rfl,broad _ _ _ _⟩
  · intro i _ on
    have eq : i=0 := of_decide_eq_true on
    subst i
    have empty : ∀n,size n (fun _ => false)=0 := by intro n;induction n <;> simp_all [size]
    exact ⟨fun _ => false,sole p (by rw [empty];exact Nat.zero_le _)⟩

private theorem allowed_group {m : Nat} {s : Mark} (e : s 0=false) :
    Group (m+1) FirstOnly s := by
  intro j _ b
  cases j with
  | zero => exact False.elim (Bool.noConfusion (Eq.trans e.symm b))
  | succ j => simp [eqB,FirstOnly,sameN,zero,off]

theorem meet_law : MeetLaw := by
  intro t k m p s fit clean
  obtain ⟨necessary,equal⟩ := EveryQuote.sharp_law t k
  have h := touch_law _ _ _ _ _ _ s (focus_law t k m p) (allowed_group clean)
  constructor
  · intro req b hb
    obtain ⟨a,l,_,only⟩ := necessary b hb
    obtain ⟨x,hx,on,pass⟩ := h.mp req a (sole p l)
    cases x with
    | zero => exact False.elim (Bool.noConfusion (Eq.trans (Eq.symm clean) on))
    | succ j =>
      have bound : j<m := Nat.lt_of_succ_lt_succ hx
      exact ⟨j,bound,Eq.symm (only _ (fit _ bound) ((copy_ok _ _ _ _ _).mp pass)),on⟩
  · intro hit
    apply h.mpr
    intro a test
    obtain ⟨b,hb,v⟩ := (equal a test.1).mpr ⟨0,Nat.zero_lt_succ _,fun _ _ _ => rfl⟩
    obtain ⟨j,hj,e,y⟩ := hit b hb
    change p j=b at e
    subst b
    exact ⟨j+1,Nat.succ_lt_succ hj,y,(copy_ok _ _ _ _ _).mpr v⟩

private theorem gate_iff {t k m : Nat} {p : View} {s : Mark}
    (fit : Fits m (Ways t k) p) (clean : s 0=false) :
    Gate t k (m+1) (Copies t k p) FirstOnly 0 s=false ↔ Hits (Ways t k) m p s :=
  Iff.trans (Iff.symm (group_law _ _ _ _ _ _ _ (focus_law t k m p) (allowed_group clean)))
    (meet_law t k m p s fit clean)

private theorem clear {s : Mark} {j : Nat} (e : s 0=false) : Erase s j 0=false := by
  simp [Erase,andB,e]

private theorem erased_iff {s : Mark} {i j : Nat} :
    Erase s (i+1) (j+1)=true ↔ s (j+1)=true ∧ j≠i := by
  simp [Erase,andB,notB,sameN];intro _;exact not_congr eq_comm

theorem single_law : SingleLaw := by
  intro t k m p s fit
  constructor
  · rintro ⟨group,no,each⟩
    have clean : s 0=false := by
      cases eq : s 0 with
      | false => rfl
      | true => exact Bool.noConfusion (show true=false from group 0 (Nat.zero_lt_succ _) eq)
    have hit := (gate_iff fit clean).mp no
    refine ⟨clean,hit,?_⟩
    intro j h lj lh same yj yh
    change p j=p h at same
    change j=h
    apply Decidable.byContradiction;intro ne
    have e := each (j+1) (Nat.succ_lt_succ lj) yj
    refine Bool.noConfusion (Eq.trans (Eq.symm e) ((gate_iff fit (clear clean)).mpr ?_))
    intro b hb
    obtain ⟨x,lx,ex,yx⟩ := hit b hb
    by_cases a : x=j
    · subst x
      exact ⟨h,lh,Eq.trans same.symm ex,erased_iff.mpr ⟨yh,Ne.symm ne⟩⟩
    · exact ⟨x,lx,ex,erased_iff.mpr ⟨yx,a⟩⟩
  · rintro ⟨clean,hit,single⟩
    refine ⟨allowed_group clean,(gate_iff fit clean).mpr hit,?_⟩
    intro x l on
    cases x with
    | zero => exact False.elim (Bool.noConfusion (Eq.trans (Eq.symm clean) on))
    | succ j =>
      have hj : j<m := Nat.lt_of_succ_lt_succ l
      change Gate _ _ _ _ _ _ _=true
      cases e : Gate t k (successor m) (Copies t k p) FirstOnly zero (Erase s (j+1)) with
      | true => rfl
      | false =>
        obtain ⟨h,lh,eqv,y⟩ := (gate_iff fit (clear clean)).mp e _ (fit j hj)
        obtain ⟨yh,ne⟩ := erased_iff.mp y
        exact False.elim (ne (single h j lh hj eqv yh on))

private theorem blocks_iff {p : View} {a : Mark} {j b : Nat} :
    Blocks p a b j=true ↔ p j=b ∧ a j=true := by
  simp [Blocks,andB,sameN]

private theorem read_pick {n m : Nat} {p w : View} {a : Mark}
    (h : Choices n m (Blocks p a) w) {b : Nat} (hb : b<n) :
    w b<m ∧ p (w b)=b ∧ a (w b)=true :=
  ⟨(h b hb).1,blocks_iff.mp (h b hb).2⟩

theorem choice_law : ChoiceLaw := by
  intro t k m p a s fit
  constructor
  · rintro ⟨law,ok⟩
    obtain ⟨clean,hit,single⟩ := (single_law _ _ _ _ _ fit).mp law
    let data := fun b j => j<m ∧ p j=b ∧ s (j+1)=true
    have choose_one : ∀b,∃j,b<Ways t k → data b j := by
      intro b
      by_cases l : b<Ways t k
      · obtain ⟨j,e⟩ := hit b l;exact ⟨j,fun _ => e⟩
      · exact ⟨0,fun h => False.elim (l h)⟩
    let w : View := fun b => Classical.choose (choose_one b)
    have take : ∀b,b<Ways t k → data b (w b) := fun b => Classical.choose_spec (choose_one b)
    refine ⟨w,?_,clean,?_⟩
    · intro b hb
      obtain ⟨hw,eq,on⟩ := take b hb
      exact ⟨hw,blocks_iff.mpr ⟨eq,ok _ hw on⟩⟩
    · intro j hj
      obtain ⟨hw,eq,on⟩ := take (p j) (fit _ hj)
      constructor
      · exact fun h => single _ _ hw hj eq on h
      · intro e
        change w (p j)=j at e
        rw [e] at on;exact on
  · rintro ⟨w,c,clean,showing⟩
    refine ⟨(single_law _ _ _ _ _ fit).mpr ⟨clean,?_,?_⟩,?_⟩
    · intro b hb
      obtain ⟨hx,e,_⟩ := read_pick c hb
      refine ⟨w b,hx,e,(showing _ hx).mpr ?_⟩
      rw [e];rfl
    · intro j h lj lh e y z
      have x : w (p j)=j := (showing j lj).mp y
      have v : w (p h)=h := (showing h lh).mp z
      exact Eq.trans x.symm (Eq.trans (congrArg w e) v)
    · intro j hj on
      have ok := (read_pick c (fit j hj)).2.2
      have e : w (p j)=j := (showing j hj).mp on
      rw [e] at ok
      exact ok

private theorem compare_rows {n m : Nat} {p w v : View} {a s u : Mark}
    (fit : Fits m n p) (picks : Choices n m (Blocks p a) w)
    (g : Shows m p w s) (h : Shows m p v u) :
    (∀b,b<n → w b=v b) ↔ EqualOn (m+1) s u := by
  constructor
  · intro eq i hi
    cases i with
    | zero => exact Eq.trans g.1 (Eq.symm h.1)
    | succ j =>
      have l := Nat.lt_of_succ_lt_succ hi
      have z := eq (p j) (fit j l)
      have y : s (j+1)=true ↔ u (j+1)=true :=
        Iff.trans (g.2 _ l) (Iff.trans (by rw [z]) (Iff.symm (h.2 _ l)))
      change s (j+1)=u (j+1)
      cases es : s (j+1) <;> cases eu : u (j+1) <;> simp_all
  · intro eq b hb
    obtain ⟨j,e,_⟩ := read_pick picks hb
    have on : s (w b+1)=true := (g.2 _ j).mpr (by rw [e];rfl)
    have also : u (w b+1)=true := Eq.trans (Eq.symm (eq _ (Nat.succ_lt_succ j))) on
    have ev : v (p (w b))=w b := (h.2 _ j).mp also
    rw [e] at ev
    exact ev.symm

private theorem display (m : Nat) (p w : View) : ∃s,Shows m p w s := by
  refine ⟨fun i => andB (notB (sameN i 0)) (sameN (w (p (i-1))) (i-1)),rfl,?_⟩
  intro j _
  simp [andB,notB,sameN,successor,eqB,lit,eqN,iffP]
  exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

theorem index_law : IndexLaw := by
  intro t k m p a fit
  refine ⟨?_,?_,?_,?_⟩
  · rintro z s ⟨w,c,e,g⟩
    change Serial _ _ _ _=z at e
    subst z
    exact ⟨range_law _ _ _ _ c,(choice_law _ _ _ _ _ _ fit).mpr ⟨w,c,g⟩⟩
  · intro z l
    obtain ⟨w,c,e⟩ := fill_law _ _ _ z l
    obtain ⟨s,g⟩ := display m p w
    exact ⟨s,w,c,e,g⟩
  · intro s valid
    obtain ⟨w,c,g⟩ := (choice_law _ _ _ _ _ _ fit).mp valid
    exact ⟨_,w,c,rfl,g⟩
  · rintro z y s u ⟨w,c,e,g⟩ ⟨v,b,x,h⟩
    change Serial _ _ _ _=z at e
    change Serial _ _ _ _=y at x
    subst z;subst y
    exact Iff.trans (unique_law _ _ _ _ _ c b) (compare_rows fit c g h)

private theorem pick_finite {α : Type} (fallback : α) {n : Nat} {P : Nat → α → Prop}
    (h : ∀i,i<n → ∃x,P i x) : ∃w : Nat → α,∀i,i<n → P i (w i) := by
  have all : ∀i,∃x,i<n → P i x := by
    intro i
    by_cases l : i<n
    · obtain ⟨x,y⟩ := h i l;exact ⟨x,fun _ => y⟩
    · exact ⟨fallback,fun k => False.elim (l k)⟩
  exact ⟨fun i => Classical.choose (all i),fun i => Classical.choose_spec (all i)⟩

theorem space_law : SpaceLaw := by
  rintro m q f page h ⟨info,all,covered,inverse⟩
  obtain ⟨v,hv⟩ := pick_finite (fun _ => false) (P:=page) all
  constructor
  · rintro ⟨u,has⟩
    obtain ⟨pos,use⟩ := pick_finite 0 (n:=q)
        (P:=fun i j => j<h ∧ EqualOn m (v i) (u j))
        (fun i li => has _ (info i _ (hv i li)).2)
    apply (RunNames.capacity_law _ _).mp
    refine ⟨pos,fun i l => (use i l).1,(RunNames.label_law _ _).mpr ?_⟩
    intro i j li lj e
    apply (inverse i j _ _ (hv i li) (hv j lj)).mpr
    intro x lx
    have a : v i x=u (pos i) x := (use i li).2 _ lx
    have b : v j x=u (pos j) x := (use j lj).2 _ lx
    exact a.trans ((congrArg (fun k => u k x) e).trans b.symm)
  · intro price
    refine ⟨v,?_⟩
    intro s valid
    obtain ⟨i,hi⟩ := covered s valid
    have l := (info _ _ hi).1
    exact ⟨i,Nat.lt_of_lt_of_le l price,(inverse _ _ _ _ hi (hv _ l)).mp rfl⟩

private theorem specialize_index {m q : Nat} {f g : Family} {page : Labeling}
    (h : Indexed m q f page) (e : ∀s,f s ↔ g s) : Indexed m q g page := by
  obtain ⟨info,all,covered,inverse⟩ := h
  exact ⟨fun i s hs => ⟨(info _ _ hs).1,(e s).mp (info _ _ hs).2⟩,all,
    fun s ok => covered s ((e s).mpr ok),inverse⟩

theorem price_law : PriceLaw := by
  intro t k m p h fit
  apply space_law _ _ _ (Page (Ways t k) m p AllRows) h
  exact specialize_index (index_law t k m p AllRows fit)
    (fun _ => ⟨fun x => x.1,fun x => ⟨x,fun _ _ _ => rfl⟩⟩)

private theorem late_iff (m : Nat) (r : View) (s : Mark) :
    (∀j,j<m → s (j+1)=true → Late r j=true) ↔ ¬EarlierOne (m+1) r 0 s := by
  constructor
  · rintro h ⟨j,l,y,t⟩
    cases j with
    | zero => exact Nat.lt_irrefl _ t
    | succ j =>
      have a := h j (Nat.lt_of_succ_lt_succ l) y
      change r (j+1)<r 0 at t
      simp [Late,lower,notB,successor,zero,t] at a
  · intro no j hj on
    have bad : ¬r (j+1)<r 0 := fun l => no ⟨j+1,Nat.succ_lt_succ hj,on,l⟩
    simp [Late,lower,notB,successor,zero,bad]

theorem missing_law : MissingLaw := by
  intro t k m p r fit
  apply specialize_index (index_law t k m p (Late r) fit)
  intro s
  exact ⟨fun h => ⟨h.1,(late_iff m r s).mp h.2⟩,
         fun h => ⟨h.1,(late_iff m r s).mpr h.2⟩⟩

private theorem empty_iff (m : Nat) (s : Mark) :
    size m s=0 ↔ ∀i,i<m → s i=false := by
  constructor
  · intro z i hi
    cases eq : s i with
    | false => rfl
    | true => have a := strict_size hi eq;omega
  · intro no
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [size,ih (fun i hi => no _ (Nat.lt_succ_of_lt hi)),no m (Nat.lt_succ_self _)];rfl

theorem tally_law : TallyLaw := by
  intro n m p r
  change Volume n m (Blocks p (Late r))=0 ↔
    ∃b,b<n ∧ ∀j,j<m → p j=b → r (j+1)<r 0
  induction n with
  | zero => simp [Volume,scan,one]
  | succ n ih =>
    rw [step_vol,Nat.mul_eq_zero,ih,empty_iff]
    constructor
    · rintro (⟨b,hb,y⟩|empty)
      · exact ⟨b,Nat.lt_succ_of_lt hb,y⟩
      · refine ⟨n,Nat.lt_succ_self n,?_⟩
        intro j hj e
        have v := empty j hj
        simp [Blocks,sameN,andB,e,Late,successor,notB,lower,zero] at v
        exact of_decide_eq_true v
    · rintro ⟨b,hb,y⟩
      by_cases small : b<n
      · exact Or.inl ⟨b,small,y⟩
      · have z : b=n := by omega
        subst b;right
        intro j l
        by_cases e : p j=n
        · simp [Blocks,sameN,andB,e,Late,successor,notB,lower,zero,y j l e]
        · simp [Blocks,sameN,andB,e]

theorem decision_law : DecisionLaw := by
  intro t k m p r fit ord
  obtain ⟨info,all,covered,_⟩ := missing_law t k m p r fit
  have bridge := complete_law _ _ _ _ _ _ (focus_law t k m p).1 ord
  constructor
  · intro works
    change Total (Ways t k) m p (Late r)=0
    apply Nat.eq_zero_of_not_pos
    intro l
    obtain ⟨s,has⟩ := all 0 l
    obtain ⟨rule,bad⟩ := (info _ _ has).2
    exact bad (bridge.mp works 0 (Nat.zero_lt_succ _) rfl s rule)
  · intro free
    apply bridge.mpr
    intro i _ on s law
    have eq : i=0 := of_decide_eq_true on
    subst i
    apply Classical.byContradiction
    intro bad
    obtain ⟨z,atZ⟩ := covered s ⟨law,bad⟩
    have l : z<Total (Ways t k) m p (Late r) := (info _ _ atZ).1
    exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun x => z<x) free) l)

theorem challenge_law : ChallengeLaw := by
  intro t k m p z s fit page
  have focus := focus_law t k m p
  have law := ((index_law t k m p AllRows fit).1 z s page).2.1
  have avoid := avoid_law _ _ _ _ _ _ _ focus law.1
  refine ⟨avoid.1,removal_law _ _ _ _ _ _ _ focus law,?_⟩
  intro u other
  have req := (group_law _ _ _ _ _ _ _ focus other.1).mpr other.2.1
  constructor
  · intro absent j l
    exact Eq.symm ((one_law _ _ _ _ _ _ _ _ _ focus law focus.2.1 focus.2.2 other.1 req absent).2 j l)
  · rintro same ⟨j,l,on,early⟩
    exact avoid.2.1 ⟨j,l,Eq.trans (same _ l) on,early⟩

private theorem key_at (n j : Nat) : Twins n j=if j<n then j else j-n := by
  simp [Twins,choose,lower,minus]

private theorem double_size (n b : Nat) (l : b<n) :
    size (n+n) (Blocks (Twins n) AllRows b)=2 := by
  let q := Blocks (Twins n) AllRows b
  have first : ∀h,h≤n → size h q=if b<h then 1 else 0 := by
    intro h
    induction h with
    | zero => simp [size]
    | succ h ih =>
      intro v
      have e : q h=true ↔ h=b := by simp [q,blocks_iff,key_at,show h<n by omega,AllRows,lit]
      rw [size,ih (by omega)]
      simp only [e]
      split <;> split <;> split <;> omega
  have last : ∀h,size (n+h) q=1+(if b<h then 1 else 0) := by
    intro h
    induction h with
    | zero => simp [first n (Nat.le_refl _),l]
    | succ h ih =>
      have e : q (n+h)=true ↔ h=b := by
        simp [q,blocks_iff,key_at,show ¬n+h<n by omega,AllRows,lit]
      rw [Nat.add_succ,size,ih]
      simp only [e]
      split <;> split <;> split <;> omega
  simpa [l] using last n

theorem twin_law : TwinLaw := by
  intro n
  constructor
  · intro j l
    change j<n+n at l
    change Twins n j<n
    rw [key_at];split <;> omega
  · have cost : ∀i,i≤n → Volume i (n+n) (Blocks (Twins n) AllRows)=2^i := by
      intro i
      induction i with
      | zero => intro _;rfl
      | succ i ih =>
        intro l
        rw [step_vol,ih (by omega),double_size _ _ (by omega),Nat.pow_succ]
    exact cost n (Nat.le_refl _)

theorem double_law : DoubleLaw := by
  intro t k h
  obtain ⟨fit,count⟩ := twin_law (Ways t k)
  unfold eqN at count
  rw [← count]
  exact price_law t k _ _ h fit

theorem seventeen_law : SeventeenLaw := by
  intro h
  have e := EveryQuote.example_law.1
  unfold eqN at e
  have q := double_law seventeen two h
  rw [e] at q
  exact q

end RuleBook
