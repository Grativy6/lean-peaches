import LineItems

/-! Recover chain lengths from two unlabeled lists of frequencies. -/
namespace BlindTables
open RunNames LineItems

abbrev Row := List Nat
def allRows (p : Row → Prop) := ∀ r, p r
def someRow (p : Row → Prop) := ∃ r, p r
def total (r : Row) := r.length
def blank : Row := []
def push (x : Nat) (s : Row) := x::s
def unite (s t : Row) := s++t
def sameBag (s t : Row) := s.Perm t
def bagTest (s t : Row) := s.isPerm t
def has (v : Nat) (s : Row) := v ∈ s
def useAll (f : Nat → Row) (s : Row) := s.flatMap f
def emit (n : Nat) (f : Nat → Row) := useAll f (List.range n)
def minus (x y : Nat) := x-y
def times (x y : Nat) := x*y
def ratio (x y : Nat) := x/y
def timesAll : Row → Nat
  | [] => 1
  | x::s => x*timesAll s
def chooseRow (q : Bool) (s t : Row) := if q then s else t
def longEnough (r : Row) := r.all (fun a => decide (2≤a))
def atLeast (a b : Nat) := decide (b≤a)
def oddN (a : Nat) := decide (a%2=1)
def low : Row → Nat
  | [] => 0
  | x::s => s.foldr Nat.min x
def high (s : Row) := s.foldr Nat.max 0
def cut : Row → Row → Row
  | [],s => s
  | x::r,s => cut r (s.erase x)
def rounds (read : Nat → Nat) (part : Nat → Row) : Nat → Row → Row
  | 0,_ => []
  | _+1,[] => []
  | n+1,x::r =>
    let a := read (low (x::r))
    if 2≤a ∧ a≤(x::r).length then
      a :: rounds read part n (cut (part a) (x::r))
    else []
def mass : Row → Nat
  | [] => 0
  | x::t => x+mass t

def Base : Bool → Nat → Nat → Nat :=
fun q m a => choose q (times m a) (ratio m a)

def AtIndex : Bool → Nat → Nat → Nat → Row :=
fun q m a i => chooseRow q
  (push (times m (times (successor i) (minus a i))) blank)
  (push (times (successor i) (ratio m a))
    (push (minus m (times (successor i) (ratio m a))) blank))

def Strip : Bool → Nat → Nat → Row :=
fun q m a => emit (choose q a (minus a one)) (AtIndex q m a)

def Sheet : Bool → Nat → Row → Row :=
fun q m r => useAll (Strip q m) r

def SoundPart : Bool → Nat → Nat → Prop :=
fun q m a => both (leN two a) (implies (eqB q off)
  (eqN (times a (ratio m a)) m))

def RangeOK : Bool → Nat → Row → Prop :=
fun q m r => both (ltN zero m) (allN (fun a =>
  implies (has a r) (SoundPart q m a)))

def MinimumCount : Row → Nat :=
fun u => choose (sameN (total u) zero) one (addN (low u) (high u))

def ReadPart : Bool → Nat → Nat → Nat :=
fun q m x => choose q (ratio x m) (ratio m x)

def Decode : Bool → Nat → Row → Row :=
fun q m u => rounds (ReadPart q m) (Strip q m) (total u) u

def EvenList : Row → Row :=
fun u => Decode off (MinimumCount u) u

def OddList : Row → Row → Row :=
fun u v => Decode lit (MinimumCount u) v

def Valid : Row → Row → Prop :=
fun r s => both (allN (fun a => implies (has a r) (leN two a)))
  (both (allN (fun a => implies (has a s) (leN two a)))
    (both (leN three (total s)) (eqB (oddN (total s)) lit)))

def Explains : Row → Row → Row → Row → Prop :=
fun r s u v => both (Valid r s)
  (both (sameBag u (Sheet off (timesAll r) r))
    (sameBag v (Sheet lit (timesAll r) s)))

def Possible : Row → Row → Prop :=
fun u v => someRow (fun r => someRow (fun s => Explains r s u v))

def Check : Row → Row → Row → Row → Bool :=
fun r s u v => andB (andB (longEnough r) (longEnough s))
  (andB (andB (atLeast (total s) three) (oddN (total s)))
    (andB (bagTest u (Sheet off (timesAll r) r))
      (bagTest v (Sheet lit (timesAll r) s))))

def Accept : Row → Row → Bool :=
fun u v => Check (EvenList u) (OddList u v) u v

def Drawers : Row → Row → Nat :=
fun r s => addN (times two (minus (mass r) (total r)))
  (minus (times two (mass s)) (total s))

def Side : Bool → Row → Row → Row :=
fun q r s => Sheet q (timesAll r) (chooseRow q s r)

def SameStory : Bool → Row → Row → Row → Row → Prop :=
fun q r s t w => both (Valid r s) (both (Valid t w)
  (both (eqN (Drawers r s) (Drawers t w))
  (both (eqN (timesAll r) (timesAll t))
  (both (sameBag (Side q r s) (Side q t w))
    (eqN (total (Side (notB q) r s)) (total (Side (notB q) t w)))))))

def West : Row :=
push two (push two (push four blank))

def East : Row :=
push two (push three (push three blank))

def Wings : Row :=
push two (push two (push two blank))

def North : Row :=
push two (push two (push two (push six blank)))

def South : Row :=
push three (push four (push four blank))

def RemoveLaw : Prop :=
allRows (fun u => allRows (fun v => allRows (fun w =>
  implies (sameBag u (unite v w)) (sameBag (cut v u) w))))

def EqualityLaw : Prop :=
allRows (fun r => allRows (fun s =>
  iffP (eqB (bagTest r s) lit) (sameBag r s)))

def LengthLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a =>
  eqN (total (Strip q m a)) (choose q a (times two (minus a one))))))

def FootLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a =>
  implies (leN two a) (has (Base q m a) (Strip q m a)))))

def LeastLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a => allN (fun x =>
  implies (SoundPart q m a) (implies (has x (Strip q m a)) (leN (Base q m a) x))))))

def PairLaw : Prop :=
allN (fun m => allN (fun a => allN (fun x =>
  implies (SoundPart off m a) (implies (has x (Strip off m a))
    (both (leN x m) (has (minus m x) (Strip off m a)))))))

def RatioLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a =>
  implies (ltN zero m) (implies (SoundPart q m a)
    (eqN (ReadPart q m (Base q m a)) a)))))

def WidthLaw : Prop :=
allRows (fun r => allRows (fun s =>
  implies (Valid r s) (both (RangeOK off (timesAll r) r) (RangeOK lit (timesAll r) s))))

def ScaleLaw : Prop :=
allRows (fun r => allRows (fun u =>
  implies (allN (fun a => implies (has a r) (leN two a)))
    (implies (sameBag u (Sheet off (timesAll r) r))
      (eqN (MinimumCount u) (timesAll r)))))

def HeadLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun u =>
  implies (RangeOK q m r) (implies (sameBag u (Sheet q m r))
    (implies (ltN zero (total u)) (has (ReadPart q m (low u)) r)))))))

def PeelLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun u => allN (fun a =>
  implies (has a r) (implies (sameBag u (Sheet q m r))
    (someRow (fun t => both (sameBag r (push a t))
      (sameBag (cut (Strip q m a) u) (Sheet q m t))))))))))

def RecoverLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun u =>
  implies (RangeOK q m r) (implies (sameBag u (Sheet q m r))
    (sameBag (Decode q m u) r))))))

def BothLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (both (sameBag (EvenList u) r) (sameBag (OddList u v) s))))))

def OnlyLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun t => allRows (fun w => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (implies (Explains t w u v)
    (both (sameBag r t) (sameBag s w)))))))))

def TransportLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun t => allRows (fun w => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (implies (sameBag r t)
    (implies (sameBag s w) (Explains t w u v)))))))))

def TestLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  iffP (eqB (Check r s u v) lit) (Explains r s u v)))))

def ExactLaw : Prop :=
allRows (fun u => allRows (fun v =>
  iffP (eqB (Accept u v) lit) (Possible u v)))

def RefuseLaw : Prop :=
allRows (fun u => allRows (fun v =>
  iffP (eqB (Accept u v) off) (deny (Possible u v))))

def ShuffleLaw : Prop :=
allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t =>
  implies (sameBag u w) (implies (sameBag v t) (eqB (Accept u v) (Accept w t)))))))

def QuotaLaw : Prop :=
allRows (fun u => allRows (fun v =>
  implies (Possible u v) (eqN (timesAll (EvenList u)) (MinimumCount u))))

def DoubleLaw : Prop :=
allN (fun x => allRows (fun v =>
  implies (ltN one x) (deny (Possible (push x (push x blank)) v))))

def EmptyLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (iffP (eqN (total u) zero) (eqN (total r) zero))))))

def SideLaw : Prop :=
allB (fun q => allRows (fun r => allRows (fun s => allRows (fun t => allRows (fun w =>
  implies (SameStory q r s t w) (implies (sameBag (Side (notB q) r s) (Side (notB q) t w))
     (both (sameBag r t) (sameBag s w))))))))

def WestLaw : Prop :=
both (SameStory off blank West blank East)
  (deny (sameBag (Side lit blank West) (Side lit blank East)))

def NorthLaw : Prop :=
both (SameStory lit North Wings South Wings)
  (deny (sameBag (Side off North Wings) (Side off South Wings)))



private theorem cut_step (v : Nat) (r s : Row) (h : s.Perm (v::r)) :
    (s.erase v).Perm r := by
  have p := h.erase v
  rw [List.erase_cons_head] at p
  exact p

theorem remove_law : RemoveLaw := by
  intro u v w
  change u.Perm (v++w) → (cut v u).Perm w
  induction v generalizing u with
  | nil => exact fun h => h
  | cons x s ih => exact fun h => ih _ (cut_step x _ _ h)

theorem equality_law : EqualityLaw := by
  intro r s
  exact List.isPerm_iff

private theorem emit_length (k : Nat) (f : Nat → Row)
    (h : ∀ i, (f i).length=k) (s : Row) : (s.flatMap f).length=k*s.length := by
  induction s with
  | nil => simp
  | cons i t ih => simp [h,ih,Nat.mul_succ,Nat.add_comm]

theorem length_law : LengthLaw := by
  intro q m a
  unfold eqN total Strip emit useAll
  cases q
  · rw [emit_length 2 _ (fun _ => rfl),List.length_range]
    rfl
  · rw [emit_length 1 _ (fun _ => rfl),List.length_range,Nat.one_mul]
    rfl

private theorem strip_mem (q : Bool) (m a x : Nat) :
    x ∈ Strip q m a ↔ ∃ i, i < (if q then a else a-1) ∧ x ∈ AtIndex q m a i := by
  simp [Strip,emit,useAll,choose,minus,one]

theorem foot_law : FootLaw := by
  intro q m a h
  change 2≤a at h
  apply (strip_mem q m a _).mpr
  refine ⟨0,by cases q <;> simp <;> omega,?_⟩
  cases q <;> simp [AtIndex,Base,choose,chooseRow,push,blank,successor,times,minus]

private theorem even_at {m a i : Nat} (ok : a*(m/a)=m) (p : i<a-1) :
    m/a ≤ (i+1)*(m/a) ∧ (i+1)*(m/a)+m/a ≤ m := by
  have h := Nat.mul_le_mul_right (m/a) (show (i+1)+1≤a by omega)
  rw [Nat.succ_mul,ok] at h
  exact ⟨by rw [Nat.succ_mul];omega,h⟩

theorem least_law : LeastLaw := by
  intro q m a x h hx
  obtain ⟨i,hi,v⟩ := (strip_mem q m a x).mp hx
  cases q with
  | false =>
    change i<a-1 at hi
    obtain ⟨b,e⟩ := even_at (m:=m) (a:=a) (h.2 rfl) hi
    change m/a ≤ x
    change x ∈ [(i+1)*(m/a),m-(i+1)*(m/a)] at v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    omega
  | true =>
    change i<a at hi
    change x ∈ [m*((i+1)*(a-i))] at v
    rw [List.mem_singleton] at v
    change m*a ≤ x
    rw [v,Nat.succ_mul]
    apply Nat.mul_le_mul_left
    have h1 := Nat.mul_le_mul_left i (show 1≤a-i by omega)
    rw [Nat.mul_one] at h1
    omega

theorem pair_law : PairLaw := by
  intro m a x h hx
  obtain ⟨i,hi,v⟩ := (strip_mem false m a x).mp hx
  obtain ⟨_,b⟩ := even_at (m:=m) (a:=a) (h.2 rfl) hi
  change x ∈ [(i+1)*(m/a),m-(i+1)*(m/a)] at v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  have tmp : (i+1)*(m/a) ≤ m := Nat.le_trans (Nat.le_add_right _ _) b
  have xm : x≤m := by
    rcases v with rfl|rfl
    · exact tmp
    · exact Nat.sub_le _ _
  refine ⟨xm, (strip_mem false m a (m-x)).mpr ⟨i,hi,?_⟩⟩
  change m-x ∈ [(i+1)*(m/a),m-(i+1)*(m/a)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases v with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl (Nat.sub_sub_self tmp)

theorem ratio_law : RatioLaw := by
  intro q m a hp h
  change 0<m at hp
  cases q with
  | false =>
    have k : a*(m/a)=m := h.2 rfl
    have d : 0<m/a := by
      apply Nat.pos_of_ne_zero
      intro hv
      rw [show m/a=0 by omega,Nat.mul_zero] at k
      omega
    change m/(m/a) = a
    exact (congrArg (fun x => x/(m/a)) k.symm).trans (Nat.mul_div_cancel a d)
  | true => exact Nat.mul_div_cancel_left a hp

private theorem product_pos {r : Row} (hr : ∀ a∈r, 2≤a) : 0<timesAll r := by
  induction r with
  | nil => exact Nat.zero_lt_one
  | cons x s ih =>
    have h := hr x (by simp)
    exact Nat.mul_pos (by omega : 0<x) (ih (fun a p => hr a (by simp [p])))

private theorem divisor {a : Nat} {r : Row} (p : a∈r) : a ∣ timesAll r := by
  induction r with
  | nil => simp at p
  | cons x t ih =>
    rcases List.mem_cons.mp p with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

private theorem range_first {r : Row} (hr : ∀ a∈r, 2≤a) :
    RangeOK false (timesAll r) r := by
  exact ⟨product_pos hr,fun a h => ⟨hr a h,fun _ => Nat.mul_div_cancel' (divisor h)⟩⟩

theorem width_law : WidthLaw := by
  intro r s h
  exact ⟨range_first h.1,product_pos h.1,fun a ha =>
    ⟨h.2.1 a ha,fun e => by change true=false at e; contradiction⟩⟩

private theorem minimum_aux (x : Nat) (r : Row) :
    r.foldr Nat.min x ∈ (x::r) ∧ ∀ y∈(x::r), r.foldr Nat.min x ≤ y := by
  induction r with
  | nil => simp
  | cons z r ih =>
    obtain ⟨e,b⟩ := ih
    simp only [List.foldr_cons]
    constructor
    · change min z _ ∈ _
      rw [Nat.min_def]
      split
      · simp
      · simp only [List.mem_cons] at e ⊢
        exact e.elim Or.inl (fun k => Or.inr (Or.inr k))
    · intro y h
      rcases List.mem_cons.mp h with rfl|t
      · exact Nat.le_trans (Nat.min_le_right _ _) (b _ (by simp))
      rcases List.mem_cons.mp t with rfl|k
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (b _ (by simp [k]))

private theorem two_ends {s : Row} (p : 0<s.length) :
    low s ∈ s ∧ ∀ y∈s, low s≤y := by
  cases s with
  | nil => simp at p
  | cons x r => exact minimum_aux x r

private theorem high_iff (s : Row) (z : Nat) : high s≤z ↔ ∀ y∈s, y≤z := by
  unfold high
  induction s with
  | nil => simp
  | cons x r ih => simp [Nat.max_le,ih]

private theorem size_floor (q : Bool) (m a : Nat) (h : 2≤a) :
    a≤(Strip q m a).length := by
  have le := length_law q m a
  unfold eqN total choose times two minus one at le
  cases q <;> simp at le <;> omega

private theorem more {q : Bool} {m : Nat} {r : Row}
    (p : RangeOK q m r) (a : Nat) (ha : a∈r) :
    0<(Sheet q m r).length := by
  have e : Base q m a ∈ Sheet q m r :=
    List.mem_flatMap.mpr ⟨a,ha,foot_law q m a (p.2 a ha).1⟩
  cases t : Sheet q m r with
  | nil => simp [t] at e
  | cons => simp

private theorem pair_table {r u : Row} {m : Nat} (p : RangeOK false m r)
    (h : u.Perm (Sheet false m r)) (x : Nat) (hx : x∈u) :
    x≤m ∧ m-x∈u := by
  obtain ⟨a,e,v⟩ := List.mem_flatMap.mp (h.mem_iff.mp hx)
  have t := pair_law m a x (p.2 a e) v
  exact ⟨t.1,h.mem_iff.mpr (List.mem_flatMap.mpr ⟨a,e,t.2⟩)⟩

private theorem balance {m : Nat} {u : Row} (p : 0<u.length)
    (h : ∀ x∈u, x≤m ∧ m-x∈u) : MinimumCount u=m := by
  obtain ⟨l,j⟩ := two_ends p
  obtain ⟨w,z⟩ := h _ l
  have top : high u≤m-low u := by
    apply (high_iff _ _).mpr
    intro y y0
    obtain ⟨a,b⟩ := h y y0
    have k := j _ b
    omega
  have bot := (high_iff u (high u)).mp (Nat.le_refl _) _ z
  unfold MinimumCount choose sameN total zero addN
  simp [Nat.ne_of_gt p]
  omega

theorem scale_law : ScaleLaw := by
  intro r u hr h
  change u.Perm (Sheet false (timesAll r) r) at h
  cases r with
  | nil =>
    rw [show u=[] from h.eq_nil]
    rfl
  | cons a t =>
    have p := range_first hr
    apply balance _ (pair_table p h)
    rw [h.length_eq]
    exact more p a (by simp)

theorem head_law : HeadLaw := by
  intro q m r u p h hp
  change u.Perm (Sheet q m r) at h
  obtain ⟨l,j⟩ := two_ends (s:=u) hp
  obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp (h.mem_iff.mp l)
  have w := p.2 a ha
  have d : Base q m a ≤ low u := least_law q m a _ w z
  have f := j _ (h.mem_iff.mpr (List.mem_flatMap.mpr ⟨a,ha,foot_law q m a w.1⟩))
  have idn : ReadPart q m (low u) = a := by
    rw [Nat.le_antisymm f d]
    exact ratio_law q m a p.1 w
  rw [idn]
  exact ha

private theorem sheet_perm (q : Bool) (m : Nat) {r t : Row} (h : r.Perm t) :
    (Sheet q m r).Perm (Sheet q m t) := List.Perm.flatMap_right _ h

private theorem with_part {q : Bool} {m a : Nat} {r t u : Row} (p : u.Perm (Sheet q m r))
    (h : r.Perm (a::t)) : u.Perm (Strip q m a ++ Sheet q m t) :=
  p.trans (sheet_perm q m h)

theorem peel_law : PeelLaw := by
  intro q m r u a h p
  have f : r.Perm (a::r.erase a) := List.perm_cons_erase h
  refine ⟨_,f,remove_law _ _ _ ?_⟩
  exact with_part (q:=q) (m:=m) (r:=r) (u:=u) p f

private theorem stable {q : Bool} {m a : Nat} {r t : Row}
    (p : RangeOK q m r) (h : r.Perm (a::t)) : RangeOK q m t :=
  ⟨p.1,fun x hx => p.2 x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx))⟩

private theorem iterate (q : Bool) (m : Nat) (n : Nat) (u r : Row)
    (p : RangeOK q m r) (h : u.Perm (Sheet q m r)) (fuel : u.length≤n) :
    (rounds (ReadPart q m) (Strip q m) n u).Perm r := by
  induction n generalizing u r with
  | zero =>
    cases r with
    | nil => exact List.Perm.refl _
    | cons x t =>
      have le := more p x (by simp)
      rw [← h.length_eq] at le
      omega
  | succ n ih =>
    cases u with
    | nil =>
      cases r with
      | nil => exact List.Perm.refl _
      | cons x t =>
        have le := more p x (by simp)
        rw [← h.length_eq] at le
        simp at le
    | cons x u =>
      let a := ReadPart q m (low (x::u))
      have ha : a ∈ r := head_law q m r (x::u) p h (Nat.succ_pos _)
      obtain ⟨t,f,c⟩ := peel_law q m r (x::u) a ha h
      change r.Perm (a::t) at f
      change (cut (Strip q m a) (x::u)).Perm (Sheet q m t) at c
      have j := (with_part h f).length_eq
      rw [List.length_append] at j
      have k : 2≤a := (p.2 a ha).1
      have b := size_floor q m a k
      have ok : 2≤a ∧ a≤(x::u).length := ⟨k,by omega⟩
      have next : (cut (Strip q m a) (x::u)).length ≤ n := by
        rw [c.length_eq]
        omega
      rw [rounds,ite_eq_left ok]
      exact (List.Perm.cons _ (ih _ t (stable p f) c next)).trans f.symm

theorem recover_law : RecoverLaw := by
  intro q m r u p h
  exact iterate q m u.length u r p h (Nat.le_refl _)

theorem both_law : BothLaw := by
  intro r s u v h
  obtain ⟨w,z⟩ := width_law r s h.1
  have c : MinimumCount u=timesAll r := scale_law r u h.1.1 h.2.1
  unfold EvenList OddList
  rw [c]
  exact ⟨recover_law _ _ _ _ w h.2.1,recover_law _ _ _ _ z h.2.2⟩

theorem only_law : OnlyLaw := by
  intro r s t w u v f g
  obtain ⟨p,q⟩ := both_law _ _ _ _ f
  obtain ⟨a,b⟩ := both_law _ _ _ _ g
  unfold sameBag at *
  exact ⟨p.symm.trans a,q.symm.trans b⟩

private theorem same_product {r t : Row} (h : r.Perm t) : timesAll r=timesAll t := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun n => a*n) ih
  | swap a b t => exact Nat.mul_left_comm _ _ _
  | trans _ _ i j => exact i.trans j

theorem transport_law : TransportLaw := by
  intro r s t w u v h p q
  change r.Perm t at p
  change s.Perm w at q
  obtain ⟨⟨ar,bs,le,od⟩,a,b⟩ := h
  refine ⟨⟨fun i hi => ar _ (p.mem_iff.mpr hi), fun i hi => bs _ (q.mem_iff.mpr hi),?_⟩,?_⟩
  · unfold total at *
    rw [← q.length_eq]
    exact ⟨le,od⟩
  · unfold sameBag at a b
    rw [← same_product p]
    exact ⟨a.trans (sheet_perm _ _ p),b.trans (sheet_perm _ _ q)⟩

theorem test_law : TestLaw := by
  intro r s u v
  unfold Check Explains Valid atLeast longEnough eqB andB lit total iffP both allN
    implies has leN two three bagTest sameBag
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.isPerm_iff,and_assoc]

theorem exact_law : ExactLaw := by
  intro u v
  constructor
  · intro ok
    exact ⟨_,_,(test_law _ _ _ _).mp ok⟩
  · rintro ⟨r,s,h⟩
    obtain ⟨p,q⟩ := both_law _ _ _ _ h
    unfold sameBag at p q
    exact (test_law _ _ _ _).mpr (transport_law _ _ _ _ _ _ h p.symm q.symm)

theorem refuse_law : RefuseLaw := by
  intro u v
  change Accept u v=false ↔ ¬Possible u v
  rw [← show Accept u v=true ↔ Possible u v from exact_law u v]
  simp

private theorem reorder {u v w t : Row} (p : u.Perm w) (q : v.Perm t)
    (h : Possible u v) : Possible w t := by
  obtain ⟨r,s,f,x,y⟩ := h
  exact ⟨r,s,f,p.symm.trans x,q.symm.trans y⟩

theorem shuffle_law : ShuffleLaw := by
  intro u v w t p q
  unfold sameBag at p q
  change Accept u v = Accept w t
  cases e : Accept u v with
  | true => exact ((exact_law _ _).mpr (reorder p q ((exact_law _ _).mp e))).symm
  | false =>
    have n := (refuse_law _ _).mp e
    exact ((refuse_law _ _).mpr (fun h => n (reorder p.symm q.symm h))).symm

theorem quota_law : QuotaLaw := by
  intro u v h
  obtain ⟨r,s,e⟩ := h
  have a := (both_law _ _ _ _ e).1
  exact (same_product a).trans (show MinimumCount u=timesAll r from scale_law r u e.1.1 e.2.1).symm

private theorem twin (x : Nat) : MinimumCount [x,x]=2*x := by
  simp [MinimumCount,low,high,total,sameN,zero,addN,choose,Nat.two_mul]

private theorem twin_read (x : Nat) (hp : 0<x) : EvenList [x,x]=[2] := by
  have a : ReadPart off (2*x) (low [x,x]) = 2 := by
    change (2*x) / (min x x) = 2
    simp [Nat.mul_div_cancel _ hp]
  have b : Strip off (2*x) 2=[x,x] := by
    change [1*(2*x/2),2*x-1*(2*x/2)]=[x,x]
    rw [Nat.mul_div_cancel_left x (by decide : 0<2),Nat.one_mul]
    congr 1
    rw [Nat.two_mul,Nat.add_sub_cancel]
  unfold EvenList Decode
  rw [twin]
  change rounds (ReadPart off (2*x)) (Strip off (2*x)) 2 [x,x]=[2]
  rw [rounds,a]
  simp [cut,rounds,b]

theorem double_law : DoubleLaw := by
  intro x v hx p
  change 1<x at hx
  have a : timesAll (EvenList [x,x])=MinimumCount [x,x] := quota_law _ _ p
  rw [twin,twin_read x (by omega)] at a
  change 2*1=2*x at a
  omega

theorem empty_law : EmptyLaw := by
  intro r s u v h
  change u.length=0 ↔ r.length=0
  have p := (width_law _ _ h.1).1
  have e : u.Perm (Sheet off (timesAll r) r) := h.2.1
  rw [e.length_eq]
  cases r with
  | nil => exact Iff.rfl
  | cons a r =>
    have h0 := more p a (by simp)
    change 0<(Sheet off (timesAll (a::r)) (a::r)).length at h0
    rw [List.length_cons]
    omega

theorem side_law : SideLaw := by
  intro q r s t w h p
  obtain ⟨f,g,_,_,b,_⟩ := h
  apply only_law r s t w (Side off r s) (Side lit r s)
  · exact ⟨f,List.Perm.refl _,List.Perm.refl _⟩
  · cases q
    · exact ⟨g,b,p⟩
    · exact ⟨g,p,b⟩

theorem west_law : WestLaw := by
  have h : SameStory off blank West blank East := by
    refine ⟨?_,?_,rfl,rfl,List.Perm.refl _,rfl⟩
    · simp [Valid,both,allN,implies,has,leN,West,push,blank,two,three,four,oddN,total,eqB,lit]
    · simp [Valid,both,allN,implies,has,leN,East,push,blank,two,three,oddN,total,eqB,lit]
  refine ⟨h,fun p => ?_⟩
  have t : West.Perm East := (side_law _ _ _ _ _ h p).2
  have e := t.mem_iff.mp (show 4∈West by decide)
  exact (by decide : 4∉East) e

theorem north_law : NorthLaw := by
  have h : SameStory lit North Wings South Wings := by
    refine ⟨?_,?_,rfl,rfl,List.Perm.refl _,rfl⟩
    · simp [Valid,both,allN,implies,has,leN,North,Wings,push,blank,two,three,six,oddN,total,eqB,lit]
    · simp [Valid,both,allN,implies,has,leN,South,Wings,push,blank,two,three,four,oddN,total,eqB,lit]
  refine ⟨h,fun p => ?_⟩
  have t : North.Perm South := (side_law _ _ _ _ _ h p).1
  exact (by decide : North.length ≠ South.length) t.length_eq

end BlindTables
