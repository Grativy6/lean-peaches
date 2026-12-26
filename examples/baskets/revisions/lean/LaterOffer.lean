import RunNames

/-!
Which issuance of a quote was approved? Indices start at zero.
The reader sees the current revision, and the text and mark on the
incoming record. The age bound is supplied by the transport.
-/
namespace LaterOffer
open RunNames

def sixteen : Nat := 16
def smaller (a b : Nat) := min a b
def pick := choose
def wrap (i k : Nat) := i % k
def someReader (p : (Nat → Nat → Nat → Bool) → Prop) := ∃ f, p f

def past (text : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => past text x i + if text i = x then 1 else 0

def Eligible : Nat → Nat → Nat → Nat → Prop :=
fun n d i j => both (leN i j) (both (ltN j n) (leN j (addN i d)))

def Safe : Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n d text mark =>
  allN (fun i => allN (fun j => implies (Eligible n d i j)
    (implies (eqN (text i) (text j))
      (implies (eqN (mark i) (mark j)) (eqN i j)))))

def Knows : Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n d text mark =>
  someReader (fun read =>
    allN (fun i => allN (fun j =>
      implies (Eligible n d i j) (eqB (read j (text i) (mark i)) (sameN i j)))))

def Pressure : Nat → Nat → (Nat → Nat) → Nat → Prop :=
fun n d text slots =>
  allN (fun i => allN (fun j => allN (fun value =>
    implies (Eligible n d i j)
      (leN (past text value (successor j)) (addN (past text value i) slots)))))

def Stamp : Nat → (Nat → Nat) → Nat → Nat :=
fun slots text i => wrap (past text (text i) i) slots

def Works : Nat → Nat → (Nat → Nat) → Nat → (Nat → Nat) → Prop :=
fun n d text slots mark => both (Fits n slots mark) (Knows n d text mark)

def Twice : Nat → (Nat → Nat) → Prop :=
fun n text =>
  allN (fun i => allN (fun j => allN (fun k =>
    implies (ltN i j) (implies (ltN j k) (implies (ltN k n)
      (implies (eqN (text i) (text j)) (neN (text j) (text k))))))))

def Printer : Nat → Nat → Nat → Prop :=
fun n d slots =>
  someJoin (fun print =>
    allMap (fun text => implies (Twice n text)
      (Works n d text slots (fun i => print i (text i)))))

def ReaderLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text => allMap (fun mark =>
  iffP (Knows n d text mark) (Safe n d text mark)))))

def WindowLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text => allN (fun slots =>
  iffP (someMap (fun mark => Works n d text slots mark))
    (Pressure n d text slots)))))

def OnlineLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text => allN (fun slots =>
  iffP (Works n d text slots (Stamp slots text)) (Pressure n d text slots)))))

def TwiceLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text =>
  implies (Twice n text) (Works n d text two (Stamp two text)))))

def PrinterLaw : Prop :=
allN (fun n => allN (fun d => allN (fun slots =>
  iffP (Printer n d slots)
    (leN (smaller n (successor d)) slots))))

def QuoteLaw : Prop :=
both (allMap (fun text => implies (Twice seventeen text)
    (Works seventeen sixteen text two (Stamp two text))))
  (both (Printer seventeen sixteen (power five))
    (deny (Printer seventeen sixteen (power four))))

def Return : Nat → Nat :=
fun i => pick (sameN i one) one zero

def BackLaw : Prop :=
both (Works three two Return two (Stamp two Return))
  (deny (Knows three two Return (fun i => wrap i two)))

def AgeLaw : Prop :=
allN (fun slots => implies (ltN zero slots)
  (deny (Knows (successor slots) slots (fun _i => zero)
    (Stamp slots (fun _i => zero)))))

def NecessaryLaw : Prop :=
allN (fun n => allN (fun d => allN (fun slots =>
  implies (ltN one n) (implies (ltN zero d)
    (iffP (allMap (fun text => implies (Twice n text)
      (someMap (fun mark => Works n d text slots mark))))
      (leN two slots))))))

theorem reader_law : ReaderLaw := by
  intro n d text mark
  constructor
  · rintro ⟨read,h⟩ i j valid a b
    have jj : Eligible n d j j := ⟨Nat.le_refl _,valid.2.1,Nat.le_add_right _ _⟩
    have r := h i j valid
    have q := h j j jj
    unfold eqN at a b ⊢
    simp only [eqB,sameN] at r q
    rw [a,b,q] at r
    exact of_decide_eq_true r.symm
  · intro safe
    refine ⟨fun j x k => decide (x = text j ∧ k = mark j),?_⟩
    intro i j fits
    have eq : (text i = text j ∧ mark i = mark j) ↔ i = j :=
      ⟨fun e => safe i j fits e.1 e.2,fun e => by subst i; simp⟩
    unfold eqB sameN
    simp only [eq]

variable {text : Nat → Nat} {n d k : Nat}

theorem growth (text : Nat → Nat) (x i j : Nat) (order : i ≤ j) :
    past text x i ≤ past text x j := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero order; subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact Nat.le_refl _
    · have a := ih (by omega)
      rw [past]
      omega

theorem different_marks {i j : Nat} (less : i < j) (short : j < i+k) :
    wrap i k ≠ wrap j k := by
  intro eq
  unfold wrap at eq
  have a := Nat.mod_add_div i k
  have b := Nat.mod_add_div j k
  cases Nat.le_total (j/k) (i/k) with
  | inl h => have := Nat.mul_le_mul_left k h; omega
  | inr h =>
    have lt : i/k < j/k := by
      by_cases e : i/k = j/k
      · rw [e] at a; omega
      · omega
    have t := Nat.mul_le_mul_left k (show i/k+1 ≤ j/k by omega)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega

theorem price_at_position (good : Pressure n d text k) :
    Works n d text k (Stamp k text) := by
  have bound : ∀ i j, i ≤ j → j < n → j ≤ i+d →
      past text (text i) (j+1) ≤ past text (text i) i + k :=
    fun i j l t q => good i j (text i) ⟨l,t,q⟩
  constructor
  · intro i hi
    have e := bound i i (Nat.le_refl _) hi (by omega)
    rw [past] at e
    simp only [↓reduceIte] at e
    exact Nat.mod_lt _ (show 0 < k by omega)
  · apply (reader_law _ _ _ _).mpr
    rintro i j ⟨l,t,q⟩ same equal
    change i ≤ j at l
    change j < n at t
    change j ≤ i+d at q
    unfold eqN at same equal ⊢
    unfold Stamp at equal
    rw [← same] at equal
    by_cases eq : i = j
    · exact eq
    have inc := growth text (text i) (i+1) j (by omega)
    have e := bound i j l t q
    rw [past] at inc e
    simp only [↓reduceIte, same] at inc e
    rw [same] at equal
    exact False.elim (different_marks (k:=k) (i:=past text (text j) i)
      (j:=past text (text j) j) (by omega) (by omega) equal)

theorem locate (text : Nat → Nat) (x r t : Nat) (lt : r < past text x t) :
    ∃ j < t, text j = x ∧ past text x j = r := by
  induction t with
  | zero => simp [past] at lt
  | succ t ih =>
    by_cases e : r < past text x t
    · obtain ⟨j,ht,hx,hr⟩ := ih e
      exact ⟨j,by omega,hx,hr⟩
    · rw [past] at lt
      split at lt <;> rename_i step
      · exact ⟨t,by omega,step,by omega⟩
      · omega

theorem price_forced {mark : Nat → Nat} (h : Works n d text k mark) :
    Pressure n d text k := by
  have safe := (reader_law n d text mark).mp h.2
  rintro a b x ⟨left,right,span⟩
  change a ≤ b at left
  change b < n at right
  change b ≤ a+d at span
  let start := past text x a
  let room := past text x (b+1) - start
  have positions : ∀ t < room, ∃ j, a ≤ j ∧ j ≤ b ∧ text j = x ∧
      past text x j = start+t := by
    intro t ht
    obtain ⟨j,hj,e,r⟩ := locate text x (start+t) (b+1) (by unfold room at ht; omega)
    refine ⟨j,?_,by omega,e,r⟩
    apply Nat.le_of_not_lt
    intro bad
    have q := growth text x (j+1) a bad
    rw [past,ite_eq_left e] at q
    unfold start at r
    omega
  classical
  let ix (t : Nat) := if h : t < room then Classical.choose (positions t h) else 0
  have spec (t : Nat) (ht : t < room) : a ≤ ix t ∧ ix t ≤ b ∧ text (ix t) = x ∧
      past text x (ix t) = start + t := by
    simp only [ix,dite_eq_left ht]
    exact Classical.choose_spec (positions t ht)
  have sep : Separate room (fun t => mark (ix t)) := by
    intro i j hi hj same
    obtain ⟨li,ri,xi,pi⟩ := spec i hi
    obtain ⟨lj,rj,xj,pj⟩ := spec j hj
    have e : ix i = ix j := by
      change mark (ix i) = mark (ix j) at same
      cases Nat.le_total (ix i) (ix j) with
      | inl hle =>
        exact safe _ _ ⟨hle,show ix j < n by omega,show ix j ≤ ix i+d by omega⟩
          (xi.trans xj.symm) same
      | inr hle =>
        exact Eq.symm (show ix j = ix i from safe _ _
          ⟨hle,show ix i < n by omega,show ix i ≤ ix j+d by omega⟩ (xj.trans xi.symm) same.symm)
    rw [e] at pi
    unfold eqN
    omega
  have fits : Fits room k (fun t => mark (ix t)) :=
    fun t ht => h.1 _ (show ix t < n from Nat.lt_of_le_of_lt (spec t ht).2.1 right)
  have card : room ≤ k := (capacity_law room k).mp ⟨_,fits,(label_law _ _).mpr sep⟩
  change past text x (b+1) ≤ start+k
  unfold room at card
  omega

theorem window_law : WindowLaw := by
  intro n d text slots
  exact ⟨fun ⟨_,ok⟩ => price_forced ok,fun h => ⟨_,price_at_position h⟩⟩

theorem online_law : OnlineLaw := by
  intro n d text slots
  exact ⟨price_forced,price_at_position⟩

private theorem sparse (t : Twice n text) : Pressure n d text 2 := by
  rintro i j x ⟨_,bound,_⟩
  unfold leN successor addN
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨a,ha,ea,ra⟩ := locate text x 0 (j+1) (by omega)
  obtain ⟨b,hb,eb,rb⟩ := locate text x 1 (j+1) (by omega)
  obtain ⟨c,hc,ec,rc⟩ := locate text x 2 (j+1) (by omega)
  have ab : a < b := Nat.lt_of_not_ge (fun le => by have := growth text x b a le;omega)
  have bc : b < c := Nat.lt_of_not_ge (fun le => by have := growth text x c b le;omega)
  exact t a b c ab bc (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hc) bound)
    (ea.trans eb.symm) (eb.trans ec.symm)

theorem twice_law : TwiceLaw := by
  intro n d text t
  exact price_at_position (sparse t)

private def spike (a b i : Nat) := if i = a ∨ i = b then 0 else i+1

private theorem two_spots (a b n : Nat) : Twice n (spike a b) := by
  intro i j l x y _ eq
  unfold ltN at x y
  unfold eqN spike at eq
  unfold neN spike
  split at eq <;> split at eq <;> split <;> split <;> omega

theorem printer_law : PrinterLaw := by
  intro n d slots
  constructor
  · rintro ⟨print,h⟩
    let m := min n (d+1)
    let encode (i : Nat) := print i 0
    have fits : Fits m slots encode := by
      intro i hi
      have range : i < n := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have a := (h _ (two_spots i i n)).1 i range
      simpa only [spike,or_self,↓reduceIte] using a
    have earlier (i j : Nat) (hi : i < m) (hj : j < m) (le : i ≤ j)
        (eq : print i 0 = print j 0) : i = j := by
      have good := (reader_law _ _ _ _).mp (h _ (two_spots i j n)).2
      have ei : spike i j i = 0 := by simp [spike]
      have ej : spike i j j = 0 := by simp [spike]
      unfold m at hi hj
      exact good i j ⟨le,show j < n by omega,show j ≤ i+d by omega⟩
        (ei.trans ej.symm) (by simpa only [ei,ej,eqN] using eq)
    have sep : Separate m encode := by
      intro i j hi hj eq
      cases Nat.le_total i j with
      | inl l => exact earlier i j hi hj l eq
      | inr l => exact (earlier j i hj hi l (Eq.symm eq)).symm
    exact (capacity_law m slots).mp ⟨_,fits,(label_law _ _).mpr sep⟩
  · intro bound
    change min n (d+1) ≤ slots at bound
    refine ⟨fun i _ => wrap i slots,?_⟩
    intro text _
    constructor
    · intro i hi
      change i < n at hi
      exact Nat.mod_lt _ (by omega)
    · apply (reader_law _ _ _ _).mpr
      rintro i j ⟨l,r,u⟩ _ same
      change i ≤ j at l
      change j < n at r
      change j ≤ i+d at u
      by_cases e : i = j
      · exact e
      · exact False.elim (different_marks (k:=slots) (i:=i) (j:=j) (by omega) (by omega) same)

theorem quote_law : QuoteLaw := by
  exact ⟨twice_law seventeen sixteen,
    (printer_law _ _ _).mpr (show min 17 17 ≤ 2^5 by decide),
    fun h => (show ¬min 17 17 ≤ 2^4 by decide) ((printer_law _ _ _).mp h)⟩

theorem back_law : BackLaw := by
  constructor
  · have sparse3 : Twice 3 Return := by
      intro i j k a b c
      unfold ltN at a b c
      have : i = 0 := by omega
      have : j = 1 := by omega
      have : k = 2 := by omega
      subst i j k
      intro h
      contradiction
    exact twice_law 3 2 Return sparse3
  · intro h
    have bad : 0 = 2 := (reader_law 3 2 Return _).mp h 0 2
      ⟨show 0 ≤ 2 by decide,show 2 < 3 by decide,show 2 ≤ 0+2 by decide⟩ rfl rfl
    contradiction

theorem age_law : AgeLaw := by
  intro k hk h
  change 0 < k at hk
  have tally (i : Nat) : past (fun _ => zero) zero i = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [past,ih,ite_eq_left rfl]
  have bad : 0 = k := (reader_law _ _ _ _).mp h 0 k ⟨Nat.zero_le _,Nat.lt_succ_self _,
    show k ≤ 0+k by omega⟩ rfl (by simp [eqN,Stamp,tally,wrap])
  omega

theorem necessary_law : NecessaryLaw := by
  intro n d slots hn hd
  change 1 < n at hn
  change 0 < d at hd
  constructor
  · intro all
    obtain ⟨mark,cost,ok⟩ := all _ (two_spots 0 1 n)
    have lo : mark 0 < slots := cost 0 (show 0 < n by omega)
    have hi : mark 1 < slots := cost 1 hn
    have ne : mark 0 ≠ mark 1 := by
      intro eq
      have bad : 0 = 1 := (reader_law _ _ _ _).mp ok 0 1
        ⟨Nat.zero_le _,hn,show 1 ≤ 0+d by omega⟩
        (by simp [eqN,spike]) eq
      contradiction
    change 2 ≤ slots
    omega
  · intro cap text good
    have p := twice_law n d text good
    exact ⟨_,(fun i hi => Nat.lt_of_lt_of_le (p.1 i hi) cap),p.2⟩

end LaterOffer
