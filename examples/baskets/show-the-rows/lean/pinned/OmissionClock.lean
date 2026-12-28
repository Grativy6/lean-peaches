import DecisionTime

/-! Count removal orders with a fixed sequence of omitted rows. -/
namespace OmissionClock
open RunNames LineItems EveryQuote DecisionTime

def ltBit (a b : Nat) := decide (a < b)
def quotient (a b : Nat) := a / b
def residue (a b : Nat) := a % b
def productTo (w : View) : Nat → Nat
  | 0 => 1
  | u+1 => productTo w u * w u

def insertions (step : Nat → (Nat → View) → Nat → View) : Nat → Nat → View
  | 0 => fun _ i => i
  | u+1 => step u (insertions step u)

def firstTrue : Nat → Mark → Nat
  | 0, _ => 0
  | n+1, p => let x := firstTrue n p; if p x then x else n+1

def Remaining : Nat → Mark :=
fun q j => notB (ltBit j q)

def Ready : Nat → Nat → Nat → Nat → Menu → Nat → Nat → Prop :=
fun t k b n d i q => someRead (fun a =>
  Alone t k (addN b n) d (Remaining q) (addN b i) a)

def Release : Nat → Nat → Nat → Nat → Menu → View → Prop :=
fun t k b n d h => allN (fun i => implies (ltN i n)
  (both (leN (h i) b) (both (Ready t k b n d i (h i))
    (allN (fun q => implies (Ready t k b n d i q) (leN (h i) q))))))

def Sequence : Nat → View → Prop :=
fun b r => allN (fun i => allN (fun j =>
  implies (ltN i j) (implies (ltN j b) (ltN (r i) (r j)))))

def Sorted : Nat → Nat → View → Prop :=
fun b n h => both (allN (fun i => implies (ltN i n) (leN (h i) b)))
  (allN (fun i => allN (fun j => implies (ltN i j)
    (implies (ltN j n) (leN (h j) (h i))))))

def After : Nat → Nat → View → View → Prop :=
fun b n h r => allN (fun i => implies (ltN i n)
  (allN (fun j => implies (ltN j (h i)) (ltN (r j) (r (addN b i))))))

def Allowed : Nat → Nat → View → View → Prop :=
fun b n h r => both (Order (addN b n) r) (both (Sequence b r) (After b n h r))

def History : Nat → Nat → Nat → Nat → Menu → View → Prop :=
fun t k b n d r => both (Order (addN b n) r) (both (Sequence b r)
  (Ends t k (addN b n) d r (Remaining b)))

def Width : Nat → View → View :=
fun b h j => successor (minus (addN b j) (h j))

def Count : Nat → Nat → View → Nat :=
fun b n h => productTo (Width b h) n

def Raise : Nat → Nat → Nat :=
fun p x => choose (ltBit x p) x (successor x)

def Lower : Nat → Nat → Nat :=
fun p x => choose (ltBit x p) x (minus x one)

def Insert : Nat → Nat → View → View :=
fun m p r i => choose (sameN i m) p (Raise p (r i))

def Extract : Nat → View → View :=
fun m r i => Lower (r m) (r i)

def Unrank : Nat → Nat → View → Nat → View :=
fun b n h => insertions
  (fun j old z => Insert (addN b j) (addN (h j) (residue z (Width b h j)))
    (old (quotient z (Width b h j)))) n

def Agree : Nat → View → View → Prop :=
fun m r u => allN (fun i => implies (ltN i m) (eqN (r i) (u i)))

def Enumerates : Nat → Nat → View → Prop :=
fun b n h => both
  (allN (fun z => implies (ltN z (Count b n h)) (Allowed b n h (Unrank b n h z))))
  (allMap (fun r => implies (Allowed b n h r) (someN (fun z => both (ltN z (Count b n h))
    (both (Agree (addN b n) (Unrank b n h z) r)
      (allN (fun w => implies (ltN w (Count b n h))
        (implies (Agree (addN b n) (Unrank b n h w) r) (eqN z w)))))))))

def Rise : Nat → Nat → Nat → Nat → Menu → View :=
fun t k b n d i => firstTrue b (fun q =>
  Lock t k (addN b n) d (Remaining q) (addN b i))

def ThreeWaits : View :=
fun i => minus two i

def BothWait : View :=
fun i => choose (ltBit i two) two zero

def ReadyLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allN (fun i => allN (fun p => allN (fun q =>
  implies (leN p q) (implies (Ready t k b n d i p) (Ready t k b n d i q))))))))))

def RiseLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  implies (FinalOnly t k (addN b n) d (Remaining b))
    (Release t k b n d (Rise t k b n d)))))))

def TimedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h => allMap (fun r => allN (fun i =>
  implies (Release t k b n d h) (implies (Sequence b r) (implies (ltN i n)
    (iffP (someRead (fun a => Timely t k (addN b n) d r (Remaining b) (addN b i) a))
      (allN (fun j => implies (ltN j (h i)) (ltN (r j) (r (addN b i))))))))))))))))

def HistoryLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h => allMap (fun r =>
  implies (Covers t k (addN b n) d (Remaining b))
    (implies (Release t k b n d h) (iffP (History t k b n d r) (Allowed b n h r))))))))))

def FrontLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allMap (fun r => allN (fun q =>
  implies (Allowed b n h r) (implies (leN q b)
    (implies (allN (fun i => implies (ltN i n) (leN q (h i))))
      (allN (fun j => implies (ltN j q) (eqN (r j) j))))))))))

def InsertLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allMap (fun r => allN (fun p =>
  implies (Sorted b (successor n) h) (implies (Allowed b n h r)
    (implies (leN (h n) p) (implies (leN p (addN b n))
      (Allowed b (successor n) h (Insert (addN b n) p r))))))))))

def ExtractLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allMap (fun r =>
  implies (Sorted b (successor n) h) (implies (Allowed b (successor n) h r)
    (both (leN (h n) (r (addN b n))) (both (leN (r (addN b n)) (addN b n))
      (Allowed b n h (Extract (addN b n) r)))))))))

def RestoreLaw : Prop :=
allN (fun m => allMap (fun r =>
  implies (Order (successor m) r)
    (Agree (successor m) (Insert m (r m) (Extract m r)) r)))

def FactorLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  eqN (Count b (successor n) h)
    (times (Count b n h) (Width b h n)))))

def PositiveLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  ltN zero (Count b n h))))

def CountLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  implies (Sorted b n h) (Enumerates b n h))))

def IndexLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h =>
  implies (Covers t k (addN b n) d (Remaining b))
    (implies (Release t k b n d h) (implies (Sorted b n h)
      (both (allN (fun z => implies (ltN z (Count b n h)) (History t k b n d (Unrank b n h z))))
        (allMap (fun r => implies (History t k b n d r) (someN (fun z => both (ltN z (Count b n h))
          (both (Agree (addN b n) (Unrank b n h z) r)
            (allN (fun w => implies (ltN w (Count b n h))
              (implies (Agree (addN b n) (Unrank b n h w) r) (eqN z w))))))))))))))))))

def FifteenLaw : Prop :=
eqN (Count two three ThreeWaits) (times three five)

def TenLaw : Prop :=
eqN (Count two three BothWait) (times two five)

def SortingLaw : Prop :=
both (eqN (Count one two Forward) four)
  (both (ltN zero (Count one two Forward))
    (deny (Allowed one two Forward (Unrank one two Forward zero))))

private theorem absent (q j : Nat) : Remaining q j=false ↔ j<q := by
  simp [Remaining,ltBit,notB]

private theorem present (q j : Nat) : Remaining q j=true ↔ q≤j := by
  simp [Remaining,ltBit,notB]

private theorem first_hit (p : Mark) (n : Nat) :
    firstTrue n p ≤ n ∧
    (∀ j,j≤n → p j=true → firstTrue n p≤j ∧ p (firstTrue n p)=true) := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro j hj hit
    have : j=0 := by omega
    subst j
    exact ⟨Nat.le_refl _,hit⟩
  | succ n ih =>
    rw [firstTrue]
    dsimp only
    split
    next yes =>
      refine ⟨by omega,?_⟩
      intro j hj hit
      by_cases old : j≤n
      · exact ih.2 j old hit
      · exact ⟨by omega,yes⟩
    next no =>
      refine ⟨Nat.le_refl _,?_⟩
      intro j hj hit
      by_cases old : j≤n
      · exact False.elim (no (ih.2 j old hit).2)
      · have : j=n+1 := by omega
        subst j
        exact ⟨Nat.le_refl _,hit⟩

theorem ready_law : ReadyLaw := by
  rintro t k b n d i p q le ⟨a,l,u,s⟩
  refine ⟨a,l,u,?_⟩
  intro j hj ne h
  exact (absent q j).mpr (Nat.lt_of_lt_of_le ((absent p j).mp (s _ hj ne h)) le)

theorem rise_law : RiseLaw := by
  intro t k b n d final i hi
  let p := fun q => Lock t k (b+n) d (Remaining q) (b+i)
  have valid : ∀ q,p q=true ↔ Ready t k b n d i q := fun _ => lock_law _ _ _ _ _ _
  have yes : p b=true := (valid b).mpr (final.2 (b+i)
    (Nat.add_lt_add_left hi b) ((present b _).mpr (Nat.le_add_right b i)))
  obtain ⟨l,least'⟩ := first_hit p b
  refine ⟨l,(valid _).mp (least' b (Nat.le_refl _) yes).2,?_⟩
  intro q ready
  by_cases old : q≤b
  · exact (least' q old ((valid q).mpr ready)).1
  · exact Nat.le_trans l (Nat.le_of_not_ge old)

theorem timed_law : TimedLaw := by
  intro t k b n d h r i given seq hi
  obtain ⟨hb,⟨a,l,y,alone⟩,least'⟩ := given i hi
  constructor
  · rintro ⟨v,⟨u,p,only⟩,early⟩ j lt
    change j<h i at lt
    by_cases ok : r j<r (b+i)
    · exact ok
    · have small : Ready t k b n d i j := by
        refine ⟨v,u,p,?_⟩
        intro x hx ne pass
        have xb : x<b := (absent _ _).mp (only _ hx ne pass)
        have before : r x<r (b+i) := early _ hx ne pass
        apply (absent j x).mpr
        rcases Nat.lt_trichotomy x j with l|e|l
        · exact l
        · subst x;contradiction
        · have : r j<r x := seq j x l xb
          omega
      exact False.elim (Nat.not_le_of_lt lt (least' j small))
  · intro enough
    refine ⟨a,⟨l,y,?_⟩,?_⟩
    · intro j hj ne pass
      exact (absent _ _).mpr (Nat.lt_of_lt_of_le ((absent _ _).mp (alone _ hj ne pass)) hb)
    · intro j hj ne pass
      exact enough j ((absent _ _).mp (alone _ hj ne pass))

theorem history_law : HistoryLaw := by
  intro t k b n d h r cover releases
  constructor
  · rintro ⟨ord,seq,result⟩
    have cert := (receipt_law _ _ _ _ _ _ ord).mp result
    refine ⟨ord,seq,?_⟩
    intro i hi
    exact (timed_law _ _ _ _ _ _ _ i releases seq hi).mp
      (cert.2 (b+i) (Nat.add_lt_add_left hi b) ((present b _).mpr (Nat.le_add_right b i)))
  · rintro ⟨ord,seq,after⟩
    refine ⟨ord,seq,(receipt_law _ _ _ _ _ _ ord).mpr ⟨cover,?_⟩⟩
    intro j hj held
    have low := (present b j).mp held
    change j<b+n at hj
    have hi : j-b<n := by omega
    have ready := (timed_law _ _ _ _ _ _ _ (j-b) releases seq hi).mpr (after (j-b) hi)
    rw [show addN b (j-b)=j from Nat.add_sub_of_le low] at ready
    exact ready

private theorem ordered_floor {b : Nat} {r : View} (seq : Sequence b r) (i : Nat) (hi : i<b) :
    i≤r i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have x := ih (by omega)
    have y : r i<r (i+1) := seq i (i+1) (Nat.lt_succ_self i) hi
    omega

private theorem no_space {m j : Nat} {r : View} (ord : Order m r)
    (hj : j<m) (back : ∀x,j<x → x<m → r j<r x) : r j≤j := by
  let f := fun i => r (j+1+i)-(r j+1)
  have hb : r j<m := ord.1 j hj
  have price : m-(j+1) ≤ m-(r j+1) := by
    apply (capacity_law _ _).mp
    refine ⟨f,?_,(label_law _ _).mpr ?_⟩
    · intro i hi
      change i<m-(j+1) at hi
      have lim : r (j+1+i)<m := ord.1 _ (show j+1+i<m by omega)
      have more := back (j+1+i) (by omega) (by omega)
      change f i<m-(r j+1)
      unfold f
      omega
    · intro i l hi hl e
      change i<m-(j+1) at hi
      change l<m-(j+1) at hl
      have a : j+1+i<m := by omega
      have b : j+1+l<m := by omega
      have p := back _ (show j<j+1+i by omega) a
      have q := back _ (show j<j+1+l by omega) b
      change r (j+1+i)-(r j+1)=r (j+1+l)-(r j+1) at e
      have eq : r (j+1+i)=r (j+1+l) := by omega
      have h : j+1+i=j+1+l := ord.2 _ _ a b eq
      change i=l
      omega
  omega

theorem front_law : FrontLaw := by
  rintro b n h r q ⟨ord,seq,after⟩ qb through j jq
  change j<q at jq
  change q≤b at qb
  have jb : j<b := by omega
  apply Nat.le_antisymm _ (ordered_floor seq j jb)
  apply no_space ord (show j<b+n by omega)
  intro x l u
  change x<b+n at u
  by_cases e : x<b
  · exact seq _ _ l e
  · have i : x-b<n := by omega
    have hx := Nat.lt_of_lt_of_le jq (show q≤h (x-b) from through _ i)
    have a : r j < r (b+(x-b)) := after _ i _ hx
    rwa [Nat.add_sub_of_le (by omega)] at a

private theorem rising {p x y : Nat} (h : x<y) : Raise p x<Raise p y := by
  simp only [Raise,choose,ltBit,decide_eq_true_eq,successor]
  split <;> split <;> omega

private theorem lowering {p x y : Nat} (h : x<y) (ne : y≠p) (ne' : x≠p) : Lower p x<Lower p y := by
  simp only [Lower,choose,ltBit,decide_eq_true_eq,minus,one]
  split <;> split <;> omega

private theorem shift {i m : Nat} (p : Nat) (r : View) (hi : i<m) :
    Insert m p r i=Raise p (r i) := by
  simp [Insert,choose,sameN,Nat.ne_of_lt hi]

private theorem last_slot (m p : Nat) (r : View) : Insert m p r m=p := by
  simp [Insert,choose,sameN]

private theorem insert_order {m p : Nat} {r : View} (ord : Order m r) (hp : p≤m) :
    Order (m+1) (Insert m p r) := by
  have bind : ∀x,Raise p x≠p := by
    intro x
    simp only [Raise,choose,ltBit,decide_eq_true_eq,successor]
    split <;> omega
  constructor
  · intro i hi
    change i<m+1 at hi
    change Insert m p r i<m+1
    by_cases e : i=m
    · subst i;rw [last_slot];omega
    · have lt : i<m := by omega
      have a : r i<m := ord.1 i lt
      rw [shift _ _ lt]
      simp only [Raise,choose,ltBit,decide_eq_true_eq,successor]
      split <;> omega
  · intro i j hi hj eq
    change i<m+1 at hi
    change j<m+1 at hj
    change Insert m p r i=Insert m p r j at eq
    by_cases x : i=m <;> by_cases y : j=m
    · exact Eq.trans x y.symm
    · subst i;rw [last_slot,shift _ _ (show j<m by omega)] at eq
      exact False.elim (bind _ eq.symm)
    · subst j;rw [last_slot,shift _ _ (show i<m by omega)] at eq
      exact False.elim (bind _ eq)
    · have a : i<m := by omega
      have b : j<m := by omega
      rw [shift _ _ a,shift _ _ b] at eq
      apply ord.2 i j a b
      rcases Nat.lt_trichotomy (r i) (r j) with h|h|h
      · exact False.elim ((Nat.ne_of_lt (rising (p:=p) h)) eq)
      · exact h
      · exact False.elim ((Nat.ne_of_lt (rising (p:=p) h)) eq.symm)

private theorem old_lower {m : Nat} {r : View}
    (ord : Order (m+1) r) {i : Nat} (hi : i<m) : r i ≠ r m := by
  intro eq
  exact Nat.ne_of_lt hi (ord.2 i m (show i<m+1 by omega) (Nat.lt_succ_self m) eq)

private theorem extract_order {m : Nat} {r : View} (ord : Order (m+1) r) :
    Order m (Extract m r) := by
  have p : r m<m+1 := ord.1 _ (Nat.lt_succ_self m)
  constructor
  · intro i hi
    change i<m at hi
    have ne := old_lower ord hi
    have u : r i<m+1 := ord.1 i (show i<m+1 by omega)
    change Lower (r m) (r i)<m
    simp only [Lower,choose,ltBit,decide_eq_true_eq,minus,one]
    split <;> omega
  · intro i j hi hj e
    have a := old_lower ord hi
    have b := old_lower ord hj
    change i<m at hi
    change j<m at hj
    change Lower (r m) (r i)=Lower (r m) (r j) at e
    apply ord.2 _ _ (show i<m+1 by omega) (show j<m+1 by omega)
    rcases Nat.lt_trichotomy (r i) (r j) with l|l|l
    · exact False.elim (Nat.ne_of_lt (lowering l b a) e)
    · exact l
    · exact False.elim (Nat.ne_of_lt (lowering l a b) e.symm)

theorem insert_law : InsertLaw := by
  intro b n h r p sorted ok hp endp
  have ord : Order (b+n) r := ok.1
  have seq := ok.2.1
  have after := ok.2.2
  have hb : h n≤b := sorted.1 n (Nat.lt_succ_self n)
  have front : ∀j,j<h n → r j=j :=
    front_law b n h r (h n) ok hb (fun i hi => sorted.2 i n hi (Nat.lt_succ_self n))
  change h n≤p at hp
  refine ⟨insert_order ord endp,?_,?_⟩
  · intro i j l u
    change i<j at l
    change j<b at u
    unfold addN
    rw [shift _ _ (show i<b+n by omega),shift _ _ (show j<b+n by omega)]
    exact rising (seq _ _ l u)
  · intro i hi j hj
    have lo : j<h i := hj
    have up : h i≤b := sorted.1 i hi
    change i<n+1 at hi
    change Insert (b+n) p r j<Insert (b+n) p r (b+i)
    rw [shift _ _ (show j<b+n by omega)]
    by_cases e : i=n
    · subst i
      rw [last_slot,front j lo]
      simp [Raise,ltBit,choose,show j<p by omega]
    · have l : i<n := by omega
      rw [shift _ _ (show b+i<b+n by omega)]
      exact rising (after i l j hj)

theorem extract_law : ExtractLaw := by
  intro b n h r sorted ok
  have ord : Order (b+n+1) r := ok.1
  have seq := ok.2.1
  have after := ok.2.2
  have last : r (b+n)<b+n+1 := ord.1 _ (Nat.lt_succ_self _)
  refine ⟨?_,Nat.le_of_lt_succ last,extract_order ord,?_,?_⟩
  · have bound : h n≤b := sorted.1 _ (Nat.lt_succ_self n)
    change h n≤r (b+n)
    by_cases low : r (b+n)<h n
    · have l : r (b+n)<b := by omega
      have a : r (r (b+n)) < r (b+n) := after n (Nat.lt_succ_self n) _ low
      have u := ordered_floor seq (r (b+n)) l
      omega
    · omega
  · intro i j l u
    change i<j at l
    change j<b at u
    exact lowering (seq i j l u) (old_lower ord (show j<b+n by omega))
      (old_lower ord (show i<b+n by omega))
  · intro i hi j hj
    change i<n at hi
    have up : h i≤b := sorted.1 i (show i<n+1 by omega)
    change j<h i at hj
    exact lowering (after i (show i<n+1 by omega) j hj)
      (old_lower ord (show b+i<b+n by omega)) (old_lower ord (show j<b+n by omega))

theorem restore_law : RestoreLaw := by
  intro m r ord i hi
  change i<m+1 at hi
  by_cases e : i=m
  · subst i;exact last_slot _ _ _
  · have lt : i<m := by omega
    have ne := old_lower ord lt
    rw [shift _ _ lt]
    change Raise (r m) (Lower (r m) (r i))=r i
    simp only [Raise,Lower,choose,ltBit,decide_eq_true_eq,successor,minus,one]
    split <;> (try split) <;> omega

theorem factor_law : FactorLaw := by
  intro b n h
  rfl

theorem positive_law : PositiveLaw := by
  intro b n h
  change 0<Count b n h
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos ih (Nat.zero_lt_succ _)

private theorem shorter {b n : Nat} {h : View} (a : Sorted b (n+1) h) :
    Sorted b n h := by
  exact ⟨fun i l => a.1 i (Nat.lt_succ_of_lt l),
    fun i j l u => a.2 i j l (Nat.lt_succ_of_lt u)⟩

private theorem unroll (b n : Nat) (h : View) (z : Nat) :
    Unrank b (n+1) h z=Insert (b+n) (h n+z%Width b h n) (Unrank b n h (z/Width b h n)) := rfl

private theorem get_schedule {b n : Nat} {h : View} (s : Sorted b n h) (z : Nat)
    (l : z<Count b n h) : Allowed b n h (Unrank b n h z) := by
  induction n generalizing z with
  | zero =>
    refine ⟨⟨fun _ hi => hi,fun _ _ _ _ e => e⟩,fun _ _ u _ => u,?_⟩
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have pos : 0<Width b h n := Nat.zero_lt_succ _
    have hb : h n≤b := s.1 n (Nat.lt_succ_self _)
    have r := Nat.mod_lt z pos
    change z%Width b h n<b+n-h n+1 at r
    change z<Count b n h * Width b h n at l
    rw [unroll]
    exact insert_law b n h _ _ s
      (ih (shorter s) _ ((Nat.div_lt_iff_lt_mul pos).mpr l)) (Nat.le_add_right _ _)
      (show h n+z%Width b h n≤b+n by omega)

private theorem lift_agree {m p : Nat} {r u : View} (e : Agree m r u) :
    Agree (m+1) (Insert m p r) (Insert m p u) := by
  intro i hi
  change i<m+1 at hi
  by_cases a : i=m
  · subst i;rw [last_slot,last_slot];rfl
  · have l : i<m := by omega
    have y : r i=u i := e i l
    rw [shift _ _ l,shift _ _ l,y];rfl

private theorem onto {b n : Nat} {h r : View} (s : Sorted b n h) (ok : Allowed b n h r) :
    ∃ z,z<Count b n h ∧ Agree (b+n) (Unrank b n h z) r := by
  induction n generalizing r with
  | zero =>
    refine ⟨0,positive_law _ _ _,?_⟩
    have a := front_law b 0 h r b ok (Nat.le_refl _) (fun i l => False.elim (Nat.not_lt_zero i l))
    exact fun i hi => Eq.symm (a i hi)
  | succ n ih =>
    obtain ⟨u,v,short⟩ := extract_law b n h r s ok
    obtain ⟨x,hx,e⟩ := ih (shorter s) short
    change h n≤r (b+n) at u
    change r (b+n)≤b+n at v
    let w := Width b h n
    let a := r (b+n)-h n
    have pos : 0<w := Nat.zero_lt_succ _
    have small : a<w := by change r (b+n)-h n<b+n-h n+1;omega
    have bound : w*x+a < Count b n h*w := by
      have y := Nat.mul_le_mul_left w hx
      rw [Nat.mul_succ, Nat.mul_comm w (Count b n h)] at y
      omega
    refine ⟨w*x+a,bound,?_⟩
    rw [unroll]
    have mod' : (w*x+a)%w=a := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt small]
    have div' : (w*x+a)/w=x := by rw [Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero]
    change Agree (b+n+1) (Insert (b+n) (h n+(w*x+a)%w) (Unrank b n h ((w*x+a)/w))) r
    rw [mod',div',show h n+a=r (b+n) from Nat.add_sub_of_le u]
    exact fun i hi => Eq.trans (lift_agree (p:=r (b+n)) e i hi) (restore_law _ r ok.1 i hi)

private theorem unique {b n : Nat} {h : View} (s : Sorted b n h)
    {z w : Nat} (l : z<Count b n h) (u : w<Count b n h)
    (e : Agree (b+n) (Unrank b n h z) (Unrank b n h w)) : z=w := by
  induction n generalizing z w with
  | zero => change z<1 at l; change w<1 at u;omega
  | succ n ih =>
    have pos : 0<Width b h n := Nat.zero_lt_succ _
    change z<Count b n h*Width b h n at l
    change w<Count b n h*Width b h n at u
    rw [unroll,unroll] at e
    have top := e (b+n) (Nat.lt_succ_self _)
    rw [last_slot,last_slot] at top
    have same : z%Width b h n=w%Width b h n := Nat.add_left_cancel top
    rw [same] at e
    have small : z/Width b h n=w/Width b h n := by
      apply ih (shorter s) ((Nat.div_lt_iff_lt_mul pos).mpr l) ((Nat.div_lt_iff_lt_mul pos).mpr u)
      intro i hi
      have eq := e i (Nat.lt_succ_of_lt hi)
      rw [shift _ _ hi,shift _ _ hi] at eq
      exact (show ∀p x y,Raise p x=Raise p y → x=y from by
        intro p x y v
        rcases Nat.lt_trichotomy x y with a|a|a
        · exact False.elim (Nat.ne_of_lt (rising (p:=p) a) v)
        · exact a
        · exact False.elim (Nat.ne_of_lt (rising (p:=p) a) v.symm)) _ _ _ eq
    exact Eq.trans (Nat.div_add_mod z (Width b h n)).symm
      (by rw [small,same];exact Nat.div_add_mod _ _)

theorem count_law : CountLaw := by
  intro b n h s
  refine ⟨fun z l => get_schedule s z l,?_⟩
  intro r ok
  obtain ⟨z,l,e⟩ := onto s ok
  refine ⟨z,l,e,?_⟩
  intro w u v
  exact unique s l u fun i hi => Eq.trans (e i hi) (Eq.symm (v i hi))

theorem index_law : IndexLaw := by
  intro t k b n d h cover chosen sorted
  obtain ⟨yes,all⟩ := count_law b n h sorted
  exact ⟨fun z hz => (history_law _ _ _ _ _ _ _ cover chosen).mpr (yes z hz),
    fun r ok => all r ((history_law _ _ _ _ _ _ r cover chosen).mp ok)⟩

theorem fifteen_law : FifteenLaw := by
  rfl
theorem ten_law : TenLaw := by
  rfl

theorem sorting_law : SortingLaw := by
  refine ⟨rfl,positive_law _ _ _,?_⟩
  rintro ⟨_,_,after⟩
  have bad : 2<1 := after 1 (Nat.lt_succ_self _) 0 (Nat.zero_lt_succ _)
  omega

end OmissionClock
