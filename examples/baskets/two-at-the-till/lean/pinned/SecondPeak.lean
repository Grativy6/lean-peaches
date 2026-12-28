import BlindTables

/-! Read the number of cheapest cards using only the second envelope. -/
namespace SecondPeak
open RunNames LineItems BlindTables

def hits (r : Row) (x : Nat) := r.count x
def below (r : Row) (x : Nat) := high (r.filter (fun z => decide (z<x)))
def divisor : Row → Nat
  | [] => 0
  | x::s => Nat.gcd x (divisor s)
def divides (n m : Nat) := n ∣ m
def allRules (p : (Nat → Nat → Nat) → Prop) := ∀ f,p f
def eleven := 11
def sixteen := 16
def mapN (f : View) (r : Row) := r.map f
def eqR (r s : Row) := r=s

def Weight : Nat → Nat → Nat → Nat :=
fun m a i => times m (times (successor i) (minus a i))

def Span : Nat → Nat → Nat :=
fun c p => minus (addN c (addN c p)) one

def Crown : Nat → Nat → Nat → Nat :=
fun m c p => times m (times c (addN c p))

def Step : Nat → Nat → Nat :=
fun m p => times m (successor p)

def Shelf : Nat → Nat → Nat → Nat :=
fun m c p => minus (Crown m c p) (Step m p)

def Admits : Nat → Row → Row → Prop :=
fun m s v => both (RangeOK lit m s)
  (both (ltN zero (total s)) (sameBag v (Sheet lit m s)))

def Bounded : Row → Nat → Nat → Prop :=
fun v h j => allN (fun z => implies (has z v)
  (either (eqN z h) (leN z j)))

def Ridge : Row → Nat → Nat → Prop :=
fun v h j => both (eqN (high v) h) (eqN (below v (high v)) j)

def LowPair : Row → Nat → Prop :=
fun v m => Ridge v (times m two) zero

def Tall : Row → Nat → Prop :=
fun v m => both (ltN (times m three) (high v))
  (both (eqN (minus (high v) (below v (high v))) m)
    (eqN (hits v (below v (high v))) (times two (hits v (high v)))))

def Wide : Row → Nat → Prop :=
fun v m => both (leN (times m six) (high v))
  (both (eqN (minus (high v) (below v (high v))) (times m two))
    (either (eqN (hits v (below v (high v))) (hits v (high v)))
      (both (eqN (high v) (times m six)) (has (times m three) v))))

def Twin : Row → Bool :=
fun v => sameN (hits v (high v)) (hits v (below v (high v)))

def Formula : Nat → Nat → Bool → Nat :=
fun h j b => choose (orB b (atLeast (times three (minus h j)) h))
    (ratio (minus h j) two) (minus h j)

def ReadScale : Row → Nat :=
fun v => Formula (high v) (below v (high v)) (Twin v)

def GridRead : Row → Nat :=
fun v => choose (orB (sameN (high v) (divisor v))
  (sameN (hits v (high v)) (hits v (minus (high v) (divisor v)))))
    (ratio (divisor v) two) (divisor v)

def Factors : Row → Row :=
fun v => Decode lit (ReadScale v) v

def Partner : Nat → Row :=
fun m => chooseRow (sameN m one) blank (push m blank)

def Origin : Row → Row → Row → Prop :=
fun r s v => both (Valid r s) (sameBag v (Sheet lit (timesAll r) s))

def Works : Row → Prop :=
fun v => someRow (fun r => someRow (fun s => Origin r s v))

def Confirm : Row → Bool :=
fun v => andB (atLeast (ReadScale v) one)
  (andB (longEnough (Factors v))
    (andB (andB (atLeast (total (Factors v)) three) (oddN (total (Factors v))))
      (bagTest v (Sheet lit (ReadScale v) (Factors v)))))

def Copper : Row :=
push two (push two (push two (push eleven (push eleven blank))))

def Olive : Row :=
push six (push six (push sixteen blank))

def LeftMail : Row :=
Sheet lit two Copper

def RightMail : Row :=
Sheet lit one Olive

def SameWindow : Row → Row → Prop :=
fun u v => both (eqN (total u) (total v)) (both (eqN (high u) (high v))
  (both (eqN (below u (high u)) (below v (high v)))
    (eqN (hits u (high u)) (hits v (high v)))))

def Quote : Row → Nat :=
fun v => Drawers (Partner (ReadScale v)) (Factors v)

def Serves : Row → Nat → Prop :=
fun v n => allRows (fun r => allRows (fun s =>
    implies (Origin r s v) (leN (Drawers r s) n)))

def Fourteen : Row :=
push (times two four) blank

def ThirdMail : Row :=
Sheet lit (times two four) Wings

def Multiply : Nat → Row → Row :=
fun k v => mapN (fun x => times k x) v

def ValueLaw : Prop :=
allN (fun m => allN (fun a => allN (fun x =>
  iffP (has x (Strip lit m a)) (someN (fun i => both (ltN i a) (eqN x (Weight m a i)))))))

def UnitLaw : Prop :=
allN (fun m => allN (fun c => allN (fun p => allN (fun i =>
  implies (ltN zero m) (implies (leN two c) (implies (leN p one)
   (implies (ltN i (Span c p))
     (both (iffP (eqN (Weight m (Span c p) i) (Crown m c p))
       (either (eqN (successor i) c) (eqN (successor i) (addN c p))))
       (iffP (eqN (Weight m (Span c p) i) (Shelf m c p))
         (either (eqN (addN i two) c) (eqN i (addN c p))))))))))))

def BlockLaw : Prop :=
allN (fun m => allN (fun c => allN (fun p =>
  implies (ltN zero m) (implies (leN two c) (implies (leN p one)
    (both (Bounded (Strip lit m (Span c p)) (Crown m c p) (Shelf m c p))
      (both (eqN (hits (Strip lit m (Span c p)) (Crown m c p)) (successor p))
        (eqN (hits (Strip lit m (Span c p)) (Shelf m c p)) two))))))))

def ShortLaw : Prop :=
allN (fun m => allN (fun c => allN (fun p => allN (fun b => allN (fun x =>
  implies (ltN zero m) (implies (leN two c) (implies (leN p one)
    (implies (ltN b (Span c p)) (implies (has x (Strip lit m b))
      (both (leN x (Shelf m c p)) (implies (eqN x (Shelf m c p))
        (both (eqN c two) (both (eqN p one) (eqN b three))))))))))))))

def PeakLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v => allN (fun c => allN (fun p =>
  implies (Admits m s v) (implies (leN two c) (implies (leN p one)
    (implies (eqN (high s) (Span c p))
      (both (Ridge v (Crown m c p) (Shelf m c p))
        (both (eqN (hits v (Crown m c p)) (times (successor p) (hits s (Span c p))))
         (leN (times two (hits s (Span c p))) (hits v (Shelf m c p)))))))))))))

def FlatLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (implies (eqN (high s) two) (LowPair v m)))))

def ProfileLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (either (LowPair v m) (either (Tall v m) (Wide v m))))))

def BitLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (eqN (ReadScale v) m))))

def WindowLaw : Prop :=
both (Origin (push two blank) Copper LeftMail) (both (Origin blank Olive RightMail)
  (both (eqN (Drawers (push two blank) Copper) (Drawers blank Olive))
    (both (SameWindow LeftMail RightMail) (deny (eqB (Twin LeftMail) (Twin RightMail))))))

def NeedLaw : Prop :=
allRules (fun f =>
  deny (allRows (fun r => allRows (fun s => allRows (fun v =>
    implies (Origin r s v) (eqN (f (high v) (below v (high v))) (timesAll r)))))))

def DivisorLaw : Prop :=
allRows (fun v => allN (fun x =>
  iffP (divides x (divisor v)) (allN (fun z => implies (has z v) (divides x z)))))

def GridLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (either (eqN (divisor v) m) (eqN (divisor v) (times m two))))))

def SecondLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (eqN (GridRead v) m))))

def CrossLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (both (eqN (MinimumCount u) (ReadScale v))
  (eqN (MinimumCount u) (GridRead v)))))))

def PeelingLaw : Prop :=
allN (fun m => allRows (fun s => allRows (fun v =>
  implies (Admits m s v) (sameBag (Factors v) s))))

def NecessityLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Origin r s v) (both (eqN (timesAll r) (ReadScale v))
    (sameBag s (Factors v))))))

def CompletionLaw : Prop :=
allRows (fun v =>
  implies (Works v) (Origin (Partner (ReadScale v)) (Factors v) v))

def ChoicesLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  iffP (Origin r s v)
   (both (Works v) (both (Valid r s)
     (both (eqN (timesAll r) (ReadScale v)) (sameBag s (Factors v))))))))

def DecisionLaw : Prop :=
allRows (fun v =>
  iffP (eqB (Confirm v) lit) (Works v))

def NoLaw : Prop :=
allRows (fun v =>
  iffP (eqB (Confirm v) off) (deny (Works v)))

def ProductLaw : Prop :=
allRows (fun r =>
  implies (allN (fun a => implies (has a r) (leN two a)))
   (both (leN (minus (mass r) (total r)) (minus (timesAll r) one))
     (iffP (eqN (minus (mass r) (total r)) (minus (timesAll r) one))
       (leN (total r) one))))

def FloorLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Origin r s v)
    (both (leN (Drawers r s) (Quote v))
      (iffP (eqN (Drawers r s) (Quote v)) (leN (total r) one))))))

def BudgetLaw : Prop :=
allRows (fun v => allN (fun n =>
  implies (Works v) (iffP (Serves v n) (leN (Quote v) n))))

def ThreeLaw : Prop :=
both (Origin Wings Wings ThirdMail)
    (both (Origin (push two (push four blank)) Wings ThirdMail)
      (both (Origin Fourteen Wings ThirdMail)
        (both (ltN (Drawers Wings Wings) seventeen)
          (both (eqN (Drawers (push two (push four blank)) Wings) seventeen)
            (ltN seventeen (Drawers Fourteen Wings))))))

def ExposeLaw : Prop :=
allRows (fun u => allRows (fun v =>
  implies (Possible u v) (both (eqN (MinimumCount u) (ReadScale v))
    (eqN (MinimumCount u) (GridRead v)))))

def MapLaw : Prop :=
allN (fun k => allN (fun m => allRows (fun s =>
  eqR (Multiply k (Sheet lit m s)) (Sheet lit (times k m) s))))

def AmplifyLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allN (fun k =>
  implies (Origin r s v) (implies (ltN zero k)
    (Origin (Partner (times k (timesAll r))) s (Multiply k v)))))))

def MultiplyLaw : Prop :=
allRows (fun v => allN (fun k =>
  implies (Works v) (implies (ltN zero k) (both (Works (Multiply k v))
    (both (eqN (ReadScale (Multiply k v)) (times k (ReadScale v)))
       (sameBag (Factors (Multiply k v)) (Factors v)))))))

def DetachedLaw : Prop :=
allRows (fun u => allRows (fun v => allN (fun k =>
  implies (Possible u v) (implies (ltN one k) (deny (Possible u (Multiply k v)))))))



private theorem weight_at (m a i : Nat) :
    AtIndex true m a i=[Weight m a i] := rfl

theorem value_law : ValueLaw := by
  intro m a x
  change x∈(List.range a).flatMap (AtIndex true m a) ↔ ∃ i, i<a ∧ x=Weight m a i
  simp [weight_at]

private theorem distance_id {c p j : Nat} (hp : p≤1) (h : j≤c+c+p) :
    ∃ w, j*(c+c+p-j)+w*(w+p)=c*(c+p) ∧
         (j+w=c ∨ c+p+w=j) := by
  by_cases hj : j≤c
  · let w := c-j
    have a : j+w=c := by unfold w;omega
    have b : c+c+p-j=c+p+w := by omega
    refine ⟨w,?_,Or.inl a⟩
    rw [b,Nat.mul_add,Nat.mul_comm j w]
    calc
      _ = j*(c+p)+w*(j+(w+p)) := by rw [Nat.mul_add w j, Nat.add_assoc]
      _ = (j+w)*(c+p) := by rw [show j+(w+p)=c+p by omega,Nat.add_mul]
      _ = _ := by rw [a]
  · by_cases g : c+p≤j
    · let w := j-(c+p)
      have a : c+p+w=j := by unfold w;omega
      have b : c+c+p-j+w=c := by omega
      refine ⟨w,?_,Or.inr a⟩
      rw [Nat.mul_comm j,← a]
      generalize e : c+c+p-(c+p+w)=k
      have d : k+w=c := by omega
      calc
        _ = k*(c+p)+w*(k+(w+p)) := by
          rw [Nat.mul_add k (c+p) w,Nat.mul_comm k w,Nat.mul_add w k,Nat.add_assoc]
        _ = (k+w)*(c+p) := by rw [show k+(w+p)=c+p by omega,Nat.add_mul]
        _ = _ := by rw [d]
    · exact False.elim (by omega)

private theorem slot {c p m i : Nat} (hm : 0<m) (hc : 2≤c) (hp : p≤1)
    (hi : i<Span c p) :
    (Weight m (Span c p) i=Crown m c p ↔ i+1=c ∨ i+1=c+p) ∧
    (Weight m (Span c p) i=Shelf m c p ↔ i+2=c ∨ i=c+p) ∧
    (Weight m (Span c p) i=Crown m c p ∨ Weight m (Span c p) i≤Shelf m c p) := by
  unfold Weight Span minus one addN successor times at *
  unfold Shelf Crown Step minus times successor addN
  obtain ⟨w,e,t⟩ := distance_id (c:=c) (p:=p) (j:=i+1) hp (by omega)
  rw [show c+(c+p)-1-i=c+c+p-(i+1) by omega]
  have h := congrArg (m * ·) e
  rw [Nat.mul_add] at h
  have pos : 0<m*(p+1) := Nat.mul_pos hm (by omega)
  by_cases v : w=0
  · subst w
    have posc : 0<m*(c*(c+p)) := Nat.mul_pos hm (Nat.mul_pos (by omega) (by omega))
    rw [Nat.zero_mul,Nat.mul_zero] at h
    omega
  by_cases u : w=1
  · subst w
    rw [Nat.one_mul,Nat.add_comm 1] at h
    omega
  have b : p+1 < w*(w+p) := by
    have k := Nat.mul_le_mul (show 2≤w by omega) (show 2+p≤w+p by omega)
    omega
  have b2 := Nat.mul_lt_mul_of_pos_left b hm
  omega

theorem unit_law : UnitLaw := by
  intro m c p i hm hc hp hi
  exact ⟨(slot hm hc hp hi).1,(slot hm hc hp hi).2.1⟩

private theorem count_atom {f : Nat → Row} {x i : Nat} {s : Row}
    (pred : ∀ j∈s, (f j).count x=if j=i then 1 else 0) :
    (s.flatMap f).count x=s.count i := by
  induction s with
  | nil => rfl
  | cons j t ih =>
    simp only [List.flatMap_cons,List.count_append,pred j (by simp),List.count_cons,
      ih (fun z h => pred z (by simp [h])),beq_iff_eq]
    exact Nat.add_comm _ _

private theorem count_pair {f : Nat → Row} {x i j : Nat} {s : Row}
    (pred : ∀ z∈s, (f z).count x=(if z=i then 1 else 0)+(if z=j then 1 else 0)) :
    (s.flatMap f).count x=s.count i+s.count j := by
  induction s with
  | nil => rfl
  | cons z t ih =>
    simp only [List.flatMap_cons,List.count_append,pred z (by simp),List.count_cons,
      ih (fun k h => pred k (by simp [h])),beq_iff_eq]
    omega

private theorem exactly (m a x i : Nat) (hi : i<a)
    (p : ∀ j, j<a → (Weight m a j=x ↔ j=i)) : hits (Strip true m a) x=1 := by
  change ((List.range a).flatMap (AtIndex true m a)).count x=1
  rw [count_atom (i:=i) _,List.count_range,ite_eq_left hi]
  intro j h
  simp [weight_at,List.count_cons,p _ (List.mem_range.mp h)]

private theorem exactly_two (m a x i j : Nat) (hi : i<a) (hj : j<a) (ne : i≠j)
    (p : ∀ k, k<a → (Weight m a k=x ↔ k=i ∨ k=j)) : hits (Strip true m a) x=2 := by
  change ((List.range a).flatMap (AtIndex true m a)).count x=2
  rw [count_pair (i:=i) (j:=j) _,List.count_range,List.count_range,ite_eq_left hi,ite_eq_left hj]
  intro z h
  rw [weight_at,List.count_cons]
  simp only [beq_iff_eq,p _ (List.mem_range.mp h),List.count_nil,Nat.zero_add]
  split <;> split <;> split <;> omega

theorem block_law : BlockLaw := by
  intro m c p hm hc hp
  change 2≤c at hc
  change p≤1 at hp
  have n : Span c p = c+(c+p)-1 := rfl
  constructor
  · intro x h
    obtain ⟨i,hi,e⟩ := (value_law _ _ _).mp h
    unfold eqN at e
    subst x
    exact (slot hm hc hp hi).2.2
  constructor
  · rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · apply exactly m _ _ (c-1) (by omega)
      intro j hj
      rw [(slot hm hc (Nat.zero_le 1) hj).1]
      omega
    · apply exactly_two m _ _ (c-1) c (by omega) (by omega) (by omega)
      intro j hj
      rw [(slot hm hc (Nat.le_refl 1) hj).1]
      omega
  · apply exactly_two m _ _ (c-2) (c+p) (by omega) (by omega) (by omega)
    intro j hj
    rw [(slot hm hc hp hj).2.1]
    omega

private theorem lower_bound {b m k p x : Nat} (hp : p≤1) (hb : b+1≤k+k+p)
    (hx : x∈Strip true m b) : x≤m*(k*(k+p)) := by
  obtain ⟨i,hi,e⟩ := (value_law _ _ _).mp hx
  change i<b at hi
  have d := distance_id (c:=k) (p:=p) (j:=i+1) hp (by omega)
  obtain ⟨w,eq,_⟩ := d
  change x=m*((i+1)*(b-i)) at e
  rw [e]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_left (i+1)
    (show b-i≤k+k+p-(i+1) by omega))
  exact Nat.le.intro eq

theorem short_law : ShortLaw := by
  intro m c p b x hm hc hp hb hx
  change 0<m at hm
  change 2≤c at hc
  change p≤1 at hp
  change b<c+(c+p)-1 at hb
  change x∈Strip true m b at hx
  change x≤m*(c*(c+p))-m*(p+1) ∧
    (x=m*(c*(c+p))-m*(p+1) → c=2 ∧ p=1 ∧ b=3)
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · have h := lower_bound (k:=c-1) (p:=1) (by decide) (by omega) hx
    rw [show c-1+1=c by omega] at h
    have step : (c-1)*c+c=c*c := by
      rw [← Nat.succ_mul,show (c-1).succ=c by omega]
    have j := congrArg (m*·) step
    rw [Nat.mul_add] at j
    have z := Nat.mul_le_mul_left m hc
    rw [Nat.mul_two] at z
    rw [Nat.add_zero,Nat.mul_one]
    omega
  · have h := lower_bound (k:=c) (p:=0) (by decide) (by omega) hx
    rw [Nat.add_zero] at h
    rw [Nat.mul_succ c c,Nat.mul_add m (c*c) c,Nat.mul_succ m 1,Nat.mul_one]
    have h2 := Nat.mul_le_mul_left m hc
    rw [Nat.mul_two] at h2
    constructor
    · omega
    intro eq
    have : c=2 := by
      by_cases s : c>2
      · have z := Nat.mul_lt_mul_of_pos_left s hm
        rw [Nat.mul_two] at z
        omega
      · omega
    subst c
    by_cases l : b≤2
    · have lim := lower_bound (k:=1) (p:=1) (by decide) (by omega) hx
      change x ≤ m*2 at lim
      rw [Nat.mul_two] at lim
      simp only [Nat.mul_two] at eq
      omega
    · exact ⟨rfl,rfl,by omega⟩

private theorem high_iff (r : Row) (x : Nat) : high r ≤ x ↔ ∀ z∈r, z≤x := by
  unfold high
  induction r with
  | nil => simp
  | cons b t ih => simp [Nat.max_le,ih]

private theorem high_in {r : Row} (p : 0<r.length) : high r∈r := by
  induction r with
  | nil => simp at p
  | cons a t ih =>
    change max a (high t) ∈ a::t
    rw [Nat.max_def]
    split
    · cases t with
      | nil => simp [high] at *;omega
      | cons b s => exact List.mem_cons_of_mem _ (ih (by simp))
    · exact List.mem_cons_self

private theorem upper {r : Row} {x : Nat} (h : x∈r) : x≤high r :=
  (high_iff r _).mp (Nat.le_refl _) x h

private theorem hit_yes {r : Row} {x : Nat} : 0<hits r x ↔ x∈r := List.count_pos_iff

private theorem hit_none {r : Row} {x : Nat} (p : x∉r) : hits r x=0 :=
  List.count_eq_zero_of_not_mem p

private theorem identify {v : Row} {h j : Nat}
    (x : j<h) (p : Bounded v h j) (a : 0<hits v h) (b : j=0 ∨ 0<hits v j) :
    Ridge v h j := by
  have top : high v=h := by
    refine Nat.le_antisymm ((high_iff v h).mpr ?_) (upper (hit_yes.mp a))
    intro y f
    rcases p y f with e|e
    · exact Nat.le_of_eq e
    · exact Nat.le_trans e (Nat.le_of_lt x)
  refine ⟨top,?_⟩
  rw [top]
  unfold below eqN
  apply Nat.le_antisymm
  · apply (high_iff _ _).mpr
    intro y f
    obtain ⟨hy,l⟩ := List.mem_filter.mp f
    have e := of_decide_eq_true l
    exact (p y hy).elim (fun he => False.elim (Nat.ne_of_lt e he)) id
  rcases b with z|z
  · rw [z]; exact Nat.zero_le _
  · exact upper (List.mem_filter.mpr ⟨hit_yes.mp z,decide_eq_true x⟩)

private theorem step_less {m c p : Nat} (hm : 0<m) (hc : 2≤c) (hp : p≤1) :
    Step m p<Crown m c p := by
  have h := Nat.mul_le_mul hc (show 2≤c+p by omega)
  exact Nat.mul_lt_mul_of_pos_left (by change p+1<c*(c+p);omega) hm

private theorem shape {m c p : Nat} (hm : 0<m) (hc : 2≤c) (hp : p≤1)
    (s : Row) (u : ∀ a∈s, a≤Span c p) :
    Bounded (Sheet true m s) (Crown m c p) (Shelf m c p) ∧
    hits (Sheet true m s) (Crown m c p)=(p+1)*hits s (Span c p) ∧
    2*hits s (Span c p)≤hits (Sheet true m s) (Shelf m c p) ∧
    (hits (Sheet true m s) (Shelf m c p)=2*hits s (Span c p) ∨
      (c=2 ∧ p=1 ∧ 3∈s)) := by
  induction s with
  | nil =>
    exact ⟨fun y h => by exact False.elim (List.not_mem_nil h),
      (Nat.mul_zero _).symm, Nat.le_of_eq (Nat.mul_zero _),Or.inl (Nat.mul_zero _).symm⟩
  | cons a t ih =>
    obtain ⟨wt,qt,rt,st⟩ := ih (fun b h => u b (List.mem_cons_of_mem a h))
    have ub := u a List.mem_cons_self
    have aa := (Nat.lt_or_eq_of_le ub)
    have hh : Shelf m c p<Crown m c p := by
      have k := step_less (p:=p) hm hc hp
      have g : 0<Step m p := Nat.mul_pos hm (Nat.succ_pos p)
      unfold Shelf minus
      omega
    have lim : Bounded (Strip true m a) (Crown m c p) (Shelf m c p) := by
      rcases aa with l|e
      · exact fun x hx => Or.inr (short_law m c p a x hm hc hp l hx).1
      · rw [e];exact (block_law m c p hm hc hp).1
    constructor
    · intro z hz
      change z∈Strip true m a ++ Sheet true m t at hz
      exact (List.mem_append.mp hz).elim (lim z) (wt z)
    have h1 : ∀ x, hits (Sheet true m (a::t)) x=hits (Strip true m a) x+hits (Sheet true m t) x :=
      fun _ => List.count_append
    have h2 : hits (a::t) (Span c p)=hits t (Span c p)+(if a=Span c p then 1 else 0) := by
      simp [hits,List.count_cons]
    rw [h1,h1,h2]
    rcases aa with l|e
    · have nn : hits (Strip true m a) (Crown m c p)=0 := by
        apply hit_none
        intro he
        exact Nat.not_le_of_lt hh (short_law m c p a _ hm hc hp l he).1
      rw [ite_eq_right (Nat.ne_of_lt l), Nat.add_zero,nn,Nat.zero_add]
      refine ⟨qt,by omega,?_⟩
      by_cases pos : 0<hits (Strip true m a) (Shelf m c p)
      · obtain ⟨k,j,b⟩ := (short_law _ _ _ a _ hm hc hp l (hit_yes.mp pos)).2 rfl
        exact Or.inr ⟨k,j,List.mem_cons.mpr (Or.inl (Eq.symm b))⟩
      rcases st with eq|⟨f,g,z⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨f,g,List.mem_cons_of_mem _ z⟩
    · rw [ite_eq_left e]
      have hi := (block_law m c p hm hc hp).2
      unfold lit at hi
      subst a
      rw [show hits _ _=p+1 from hi.1, show hits _ _=2 from hi.2,Nat.mul_succ,Nat.mul_succ]
      refine ⟨by omega,by omega,?_⟩
      rcases st with eq|⟨f,g,z⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨f,g,List.mem_cons_of_mem _ z⟩

private theorem peaked {m c p : Nat} {s v : Row} (h : Admits m s v)
    (hc : 2≤c) (hp : p≤1) (hs : high s=Span c p) :
    Ridge v (Crown m c p) (Shelf m c p) ∧
    hits v (Crown m c p)=(p+1)*hits s (Span c p) ∧
    2*hits s (Span c p)≤hits v (Shelf m c p) ∧
    (hits v (Shelf m c p)=2*hits s (Span c p) ∨ (c=2 ∧ p=1 ∧ 3∈s)) := by
  obtain ⟨⟨hm,_⟩,pos,q⟩ := h
  change 0<m at hm
  change v.Perm (Sheet true m s) at q
  have hn := high_in (r:=s) pos
  rw [hs] at hn
  have hn' := hit_yes.mpr hn
  obtain ⟨b,l,j,t⟩ := shape hm hc hp s (fun a e => hs ▸ upper e)
  have a : ∀ x,hits v x = hits (Sheet true m s) x := fun _ => q.count_eq _
  rw [a,a]
  refine ⟨?_,l,j,t⟩
  apply identify
  · have d := step_less hm hc hp
    have k : 0<Step m p := Nat.mul_pos hm (Nat.succ_pos p)
    unfold Shelf minus
    omega
  · exact fun z e => b z (q.mem_iff.mp e)
  · rw [a,l]
    exact Nat.mul_pos (by omega) hn'
  · right;rw [a];omega

theorem peak_law : PeakLaw := by
  intro m s v c p h hc hp hs
  obtain ⟨a,b,d,_⟩ := peaked (m:=m) (c:=c) (p:=p) h hc hp hs
  exact ⟨a,b,d⟩

private theorem tiny {m : Nat} {s v : Row} (h : Admits m s v) (hs : high s=2) :
    ∀ z∈v, z=m*2 := by
  intro z hz
  have q : v.Perm (Sheet true m s) := h.2.2
  obtain ⟨a,ha,e⟩ := List.mem_flatMap.mp (q.mem_iff.mp hz)
  have k : 2≤a := (h.1.2 a ha).1
  have t := upper ha
  have t2 : a=2 := by omega
  subst a
  change z∈[m*(1*2),m*(2*1)] at e
  simp at e
  exact e

private theorem contains {m a : Nat} {s v : Row} (h : Admits m s v) (ha : a∈s) :
    m*a∈v := by
  have q : v.Perm (Sheet true m s) := h.2.2
  exact q.mem_iff.mpr (List.mem_flatMap.mpr ⟨a,ha,foot_law true m a (h.1.2 a ha).1⟩)

theorem flat_law : FlatLaw := by
  intro m s v h hs
  change high s=2 at hs
  have a := high_in (r:=s) h.2.1
  rw [hs] at a
  apply identify (Nat.mul_pos h.1.1 (by decide : 0<2))
  · exact fun z he => Or.inl (tiny h hs z he)
  · exact hit_yes.mpr (contains h a)
  · exact Or.inl rfl

private theorem odd_peak {m s v} (h : Admits m s v) (c : Nat) (hc : 2≤c)
    (hs : high s=Span c 0) : Tall v m := by
  obtain ⟨⟨u,z⟩,eq,_,t⟩ := peaked h hc (Nat.zero_le 1) hs
  have e : hits v (Shelf m c 0) = 2*hits s (Span c 0) := t.resolve_right (by omega)
  unfold Tall both ltN times eqN three minus
  unfold eqN at u z
  rw [z,u,e,eq,Nat.one_mul]
  have g : 3<c*(c+0) := Nat.lt_of_lt_of_le (by decide : 3<2*2) (Nat.mul_le_mul hc hc)
  have b := Nat.mul_lt_mul_of_pos_left g (show 0<m from h.1.1)
  refine ⟨b,?_,rfl⟩
  have k := step_less (m:=m) h.1.1 hc (Nat.zero_le 1)
  unfold Shelf minus
  rw [Nat.sub_sub_self (Nat.le_of_lt k)]
  exact Nat.mul_one _

private theorem even_peak {m s v} (h : Admits m s v) (c : Nat) (hc : 2≤c)
    (hs : high s=Span c 1) : Wide v m := by
  obtain ⟨⟨u,z⟩,eq,_,t⟩ := peaked h hc (Nat.le_refl 1) hs
  unfold Wide both leN times eqN six minus either
  unfold eqN at u z
  rw [z,u,eq]
  refine ⟨Nat.mul_le_mul_left m (Nat.mul_le_mul hc (show 3≤c+1 by omega)),?_,?_⟩
  · have k := step_less (m:=m) h.1.1 hc (Nat.le_refl 1)
    exact Nat.sub_sub_self (Nat.le_of_lt k)
  · rcases t with e|⟨rfl,_,hit⟩
    · exact Or.inl e
    · exact Or.inr ⟨rfl,contains h hit⟩

theorem profile_law : ProfileLaw := by
  intro m s v h
  have x := high_in (r:=s) h.2.1
  have hx : 2≤high s := (h.1.2 _ x).1
  by_cases e : high s=2
  · exact Or.inl (flat_law m s v h e)
  have caseSplit : (∃ c, 2≤c ∧ high s=Span c 0) ∨ (∃ c,2≤c ∧ high s=Span c 1) := by
    unfold Span addN minus one
    by_cases odd : high s%2=1
    · exact Or.inl ⟨high s/2+1, by omega, by omega⟩
    · exact Or.inr ⟨high s/2,by omega,by omega⟩
  rcases caseSplit with ⟨c,hc,z⟩|⟨c,hc,z⟩
  · exact Or.inr (Or.inl (odd_peak h c hc z))
  · exact Or.inr (Or.inr (even_peak h c hc z))

private theorem top_pos {m s v} (h : Admits m s v) : 0<hits v (high v) := by
  apply hit_yes.mpr
  apply high_in
  have k := contains h (high_in (r:=s) h.2.1)
  cases v with
  | nil => simp at k
  | cons => simp

private theorem by_profile (v : Row) (m : Nat) (hm : 0<m)
    (a : 0<hits v (high v)) (t : LowPair v m ∨ Tall v m ∨ Wide v m) :
    ReadScale v=m := by
  unfold ReadScale Formula Twin choose orB atLeast sameN ratio minus times two three
  unfold LowPair Ridge Tall Wide both eqN leN ltN minus times three six zero two either at t
  rcases t with ⟨h,b⟩|⟨g,b,n⟩|⟨w,b,n⟩
  · rw [b,h,Nat.sub_zero]
    have e : m*2≤3*(m*2) := by omega
    simp [e]
  · rw [b]
    have ne : hits v (high v)≠hits v (below v (high v)) := by omega
    have ng : ¬high v≤3*m := by omega
    simp [ne,ng]
  · rw [b]
    have d : hits v (high v)=hits v (below v (high v)) ∨ high v≤3*(m*2) := by
      rcases n with k|⟨k,_⟩
      · exact Or.inl k.symm
      · exact Or.inr (by omega)
    rcases d with e|e <;> simp [e]

theorem bit_law : BitLaw := by
  intro m s v h
  exact by_profile _ _ h.1.1 (top_pos h) (profile_law m s v h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_law : WindowLaw := by
  have l : Valid [2] Copper := by
    simp [Valid,both,allN,implies,has,leN,Copper,push,blank,eleven,two,three,total,oddN,eqB,lit]
  have r : Valid [] Olive := by
    simp [Valid,both,allN,implies,has,leN,Olive,push,blank,six,sixteen,two,three,total,oddN,eqB,lit]
  refine ⟨⟨l,List.Perm.refl _⟩,⟨r,List.Perm.refl _⟩,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  change false ≠ true
  decide

theorem need_law : NeedLaw := by
  intro f h
  obtain ⟨l,r,_,⟨_,x,y,_⟩,_⟩ := window_law
  have b : f (high LeftMail) (below LeftMail (high LeftMail))=2 := h _ _ _ l
  unfold eqN at x y
  rw [y,x] at b
  have k : f (high RightMail) (below RightMail (high RightMail))=1 := h _ _ _ r
  omega

theorem divisor_law : DivisorLaw := by
  intro v x
  change x ∣ divisor v ↔ ∀ z∈v, x∣z
  induction v with
  | nil => simp [divisor]
  | cons a t ih =>
    rw [divisor]
    constructor
    · intro h z hz
      rcases List.mem_cons.mp hz with rfl|p
      · exact Nat.dvd_trans h (Nat.gcd_dvd_left _ _)
      · exact ih.mp (Nat.dvd_trans h (Nat.gcd_dvd_right _ _)) z p
    · intro h
      exact Nat.dvd_gcd (h _ List.mem_cons_self)
        (ih.mpr (fun z p => h z (List.mem_cons_of_mem _ p)))

private theorem divides_all {m s v} (h : Admits m s v) : m ∣ divisor v := by
  apply (divisor_law v m).mpr
  intro z hz
  have q : v.Perm (Sheet true m s) := h.2.2
  obtain ⟨a,_,e⟩ := List.mem_flatMap.mp (q.mem_iff.mp hz)
  obtain ⟨i,_,r⟩ := (value_law _ _ _).mp e
  unfold eqN at r
  rw [r]
  exact Nat.dvd_mul_right _ _

private theorem divides_gap {m s v} (h : Admits m s v) :
    divisor v ∣ high v - below v (high v) := by
  have p : ∀ z∈v, divisor v ∣ z := (divisor_law v _).mp (Nat.dvd_refl _)
  apply Nat.dvd_sub (p _ (hit_yes.mp (top_pos h)))
  unfold below
  let u := v.filter (fun z => decide (z<high v))
  by_cases e : 0<u.length
  · exact p _ (List.mem_filter.mp (high_in e)).1
  · have f : u=[] := List.length_eq_zero_iff.mp (by omega)
    change divisor v ∣ high u
    rw [f]
    exact Nat.dvd_zero _

theorem grid_law : GridLaw := by
  intro m s v h
  have a := divides_gap h
  have b := divides_all h
  have p : divisor v ∣ m*2 := by
    have t := profile_law m s v h
    unfold LowPair Ridge Tall Wide both eqN times minus two zero either at t
    rcases t with ⟨u,q⟩|⟨_,z,_⟩|⟨_,z,_⟩
    · rw [q,u,Nat.sub_zero] at a;exact a
    · rw [z] at a;exact Nat.dvd_trans a (Nat.dvd_mul_right _ _)
    · rw [z] at a;exact a
  obtain ⟨z,e⟩ := b
  rw [e] at p
  have d := (Nat.mul_dvd_mul_iff_left (show 0<m from h.1.1)).mp p
  have ub := Nat.le_of_dvd (by decide : 0<2) d
  have lb : 0<z := Nat.pos_of_dvd_of_pos d (by decide)
  unfold either eqN times two
  rcases (show z=1 ∨ z=2 by omega) with rfl|rfl <;> simp [e]

private theorem skip_bin {v : Row} {m : Nat} (p : 0<m)
    (e : high v - below v (high v)=m*2) : hits v (high v-m)=0 := by
  apply hit_none
  intro named
  have k : high v-m≤below v (high v) :=
    upper (List.mem_filter.mpr ⟨named,decide_eq_true (by omega : high v-m<high v)⟩)
  omega

private theorem subset_dvd {m k n : Nat} (p : 0<m) (h : m*k ∣ m*n) :
    k ∣ n := (Nat.mul_dvd_mul_iff_left p).mp h

theorem second_law : SecondLaw := by
  intro m s v h
  have pos : 0<m := h.1.1
  have p := top_pos h
  have gd := divides_gap h
  have all := profile_law m s v h
  unfold LowPair Ridge Tall Wide both eqN ltN leN times minus two three six zero either at all
  unfold GridRead choose eqN orB sameN minus two ratio
  rcases grid_law m s v h with e|e
  · change divisor v=m at e
    rw [e]
    have q : high v≠m ∧ hits v (high v)≠hits v (high v-m) := by
      rcases all with f|⟨a,b,c⟩|⟨a,b,_⟩
      · have d : m*2 ∣ divisor v := by
          apply (divisor_law _ _).mpr
          intro z y
          have hz := upper y
          by_cases eq : z=high v
          · rw [eq,f.1];exact Nat.dvd_refl _
          · have k : z≤below v (high v) := upper
              (List.mem_filter.mpr ⟨y,decide_eq_true (Nat.lt_of_le_of_ne hz eq)⟩)
            rw [f.2] at k
            rw [show z=0 by omega]
            exact Nat.dvd_zero _
        rw [e] at d
        have d1 := Nat.le_of_dvd pos d
        omega
      · have e1 : high v-m=below v (high v) := by omega
        rw [e1]
        omega
      · rw [skip_bin pos b]
        omega
    simp [q.1,q.2]
  · change divisor v=m*2 at e
    rw [e]
    have q : high v=m*2 ∨ hits v (high v)=hits v (high v-m*2) := by
      rcases all with f|⟨_,b,_⟩|⟨_,b,c⟩
      · exact Or.inl f.1
      · rw [b,e] at gd
        have d := Nat.le_of_dvd pos gd
        omega
      · right
        rcases c with c|⟨_,hit⟩
        · rw [show high v-m*2=below v (high v) by omega,c]
        · have d : divisor v ∣ m*3 := (divisor_law _ _).mp (Nat.dvd_refl _) _ hit
          rw [e] at d
          exact False.elim ((by decide : ¬2 ∣ 3) (subset_dvd pos d))
    rcases q with a|a <;> simp [a]

private theorem from_office {r s v : Row} (h : Origin r s v) :
    Admits (timesAll r) s v := by
  have n : 3≤s.length := h.1.2.2.1
  exact ⟨(width_law r s h.1).2, show 0<s.length by omega,h.2⟩

theorem cross_law : CrossLaw := by
  intro r s u v h
  have t := from_office (r:=r) (s:=s) (v:=v) ⟨h.1,h.2.2⟩
  have e : MinimumCount u=timesAll r := scale_law _ _ h.1.1 h.2.1
  exact ⟨e.trans (Eq.symm (bit_law _ _ _ t)),e.trans (Eq.symm (second_law _ _ _ t))⟩

theorem peeling_law : PeelingLaw := by
  intro m s v h
  have b : ReadScale v=m := bit_law _ _ _ h
  unfold Factors
  rw [b]
  exact recover_law lit m s v h.1 h.2.2

theorem necessity_law : NecessityLaw := by
  intro r s v h
  have z := from_office h
  have p : (Factors v).Perm s := peeling_law _ _ _ z
  exact ⟨Eq.symm (bit_law _ _ _ z),p.symm⟩

private theorem companion {m : Nat} (hm : 0<m) :
    timesAll (Partner m)=m ∧ ∀ x∈Partner m,2≤x := by
  unfold Partner chooseRow sameN one push blank
  by_cases h : m=1
  · subst m
    simp [timesAll]
  · simp [h,timesAll]
    omega

private theorem transfer {r s t u v : Row} (h : Origin r s v)
    (w : Valid t u) (p : timesAll r=timesAll t) (z : s.Perm u) : Origin t u v := by
  refine ⟨w,?_⟩
  have hp : v.Perm (Sheet lit (timesAll r) s) := h.2
  rw [p] at hp
  exact hp.trans (List.Perm.flatMap_right _ z)

theorem completion_law : CompletionLaw := by
  intro v h
  obtain ⟨r,s,e⟩ := h
  obtain ⟨n,z⟩ := necessity_law _ _ _ e
  change timesAll r=ReadScale v at n
  change s.Perm (Factors v) at z
  have hm : 0<ReadScale v := n ▸ (show 0<timesAll r from (from_office e).1.1)
  obtain ⟨f,q⟩ := companion hm
  apply transfer e _ (n.trans f.symm) z
  refine ⟨q,fun a ha => e.1.2.1 _ (z.mem_iff.mpr ha),?_⟩
  unfold total
  rw [← z.length_eq]
  exact e.1.2.2

theorem choices_law : ChoicesLaw := by
  intro r s v
  constructor
  · intro h
    exact ⟨⟨r,s,h⟩,h.1,necessity_law r s v h⟩
  · rintro ⟨w,f,k,y⟩
    have h := completion_law _ w
    obtain ⟨e,_⟩ := necessity_law _ _ _ h
    exact transfer h f (Eq.trans e (Eq.symm k)) (List.Perm.symm y)

private theorem check_ok (v : Row) : Confirm v=true ↔
    0<ReadScale v ∧ (∀ a∈Factors v, 2≤a) ∧
    3≤(Factors v).length ∧ oddN (Factors v).length=true ∧
    v.Perm (Sheet lit (ReadScale v) (Factors v)) := by
  unfold Confirm andB atLeast one three longEnough total bagTest
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.isPerm_iff,and_assoc]
  exact Iff.rfl

theorem decision_law : DecisionLaw := by
  intro v
  constructor
  · intro yes
    obtain ⟨hm,q,k,d,z⟩ := (check_ok v).mp yes
    obtain ⟨p,t⟩ := companion hm
    refine ⟨Partner (ReadScale v), Factors v,⟨t,q,k,d⟩,?_⟩
    rw [p]
    exact z
  · intro w
    have h := completion_law _ w
    have e : timesAll (Partner (ReadScale v))=ReadScale v := (necessity_law _ _ _ h).1
    have p : 0<timesAll (Partner (ReadScale v)) := (from_office h).1.1
    have z := h.2
    rw [e] at p z
    exact (check_ok v).mpr ⟨p,h.1.2.1,h.1.2.2.1,h.1.2.2.2,z⟩

theorem no_law : NoLaw := by
  intro v
  change Confirm v=false ↔ ¬Works v
  rw [← show Confirm v=true ↔ Works v from decision_law v]
  simp

private theorem row_size (r : Row) (h : ∀ a∈r, 2≤a) :
    r.length≤mass r ∧ (r=[] ∧ timesAll r=1 ∨ 2≤timesAll r) := by
  induction r with
  | nil => exact ⟨Nat.zero_le _,Or.inl ⟨rfl,rfl⟩⟩
  | cons b t ih =>
    have x := h b List.mem_cons_self
    obtain ⟨p,q⟩ := ih (fun a ha => h a (List.mem_cons_of_mem b ha))
    rw [mass,List.length_cons,timesAll]
    have tt : 1≤timesAll t := by omega
    have j := Nat.mul_le_mul x tt
    exact ⟨by omega,Or.inr j⟩

theorem product_law : ProductLaw := by
  intro r h
  change ∀ a∈r, 2≤a at h
  unfold both leN total minus one eqN iffP
  induction r with
  | nil => simp [mass,timesAll]
  | cons a t ih =>
    have x := h a List.mem_cons_self
    have q := fun b (hb : b∈t) => h b (List.mem_cons_of_mem a hb)
    obtain ⟨p,d⟩ := row_size t q
    obtain ⟨b,_⟩ := ih q
    rw [mass,timesAll,List.length_cons]
    rcases d with ⟨rfl,_⟩|z
    · simp [mass,timesAll]
    · have j := Nat.mul_le_mul (show 1≤a-1 by omega) (show 1≤timesAll t-1 by omega)
      rw [Nat.sub_mul,Nat.mul_sub] at j
      simp only [Nat.one_mul,Nat.mul_one] at j
      cases t with
      | nil => change 2≤1 at z;omega
      | cons => simp only [List.length_cons] at b p ⊢;omega

private theorem mass_perm {r s : Row} (p : r.Perm s) : mass r=mass s := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (a+·) ih
  | swap a b t => exact Nat.add_left_comm _ _ _
  | trans _ _ i j => exact i.trans j

private theorem tall_partner (m : Nat) : mass (Partner m)-(Partner m).length=m-1 := by
  by_cases hm : m=1
  · subst m;simp [Partner,chooseRow,sameN,one,blank,mass]
  · simp [Partner,chooseRow,sameN,one,push,blank,mass,hm]

theorem floor_law : FloorLaw := by
  intro r s v h
  obtain ⟨n,z⟩ := necessity_law _ _ _ h
  change timesAll r=ReadScale v at n
  change s.Perm (Factors v) at z
  have t := product_law r h.1.1
  unfold both leN minus total one eqN iffP at t
  unfold both leN eqN iffP Quote Drawers times minus total addN two one
  rw [tall_partner,← n,← mass_perm z,← z.length_eq]
  omega

theorem budget_law : BudgetLaw := by
  intro v n h
  constructor
  · intro ok
    exact ok _ _ (completion_law v h)
  · intro bn r s o
    exact Nat.le_trans (floor_law r s v o).1 bn

theorem three_law : ThreeLaw := by
  have a : Valid Wings Wings := by
    simp [Valid,Wings,both,allN,implies,has,push,blank,leN,two,total,three,eqB,oddN,lit]
  have b : Valid [2,4] Wings := by
    simp [Valid,Wings,both,allN,implies,has,push,blank,leN,two,total,three,eqB,oddN,lit]
  have c : Valid Fourteen Wings := by
    simp [Valid,Fourteen,Wings,both,allN,implies,has,push,blank,leN,two,times,four,total,three,eqB,oddN,lit]
  exact ⟨⟨a,List.Perm.refl _⟩,⟨b,List.Perm.refl _⟩,⟨c,List.Perm.refl _⟩,
    (by decide : 15<17),rfl,(by decide : 17<23)⟩

theorem expose_law : ExposeLaw := by
  intro u v h
  obtain ⟨r,s,f⟩ := h
  exact cross_law r s u v f

private theorem scale_strip (k m a : Nat) :
    (Strip true m a).map (k*·) = Strip true (k*m) a := by
  change ((List.range a).flatMap (AtIndex true m a)).map (k*·) =
    (List.range a).flatMap (AtIndex true (k*m) a)
  generalize List.range a = r
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [List.flatMap_cons,weight_at,List.map_append,ih,List.map_cons,List.map_nil]
    unfold Weight times
    rw [Nat.mul_assoc k m]

theorem map_law : MapLaw := by
  intro k m s
  change (Sheet true m s).map (k*·) = Sheet true (k*m) s
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (Strip true m a ++ Sheet true m s).map (k*·) =
      Strip true (k*m) a ++ Sheet true (k*m) s
    rw [List.map_append,scale_strip,ih]

theorem amplify_law : AmplifyLaw := by
  intro r s v k h hk
  have m : 0<timesAll r := (from_office h).1.1
  obtain ⟨p,t⟩ := companion (Nat.mul_pos hk m)
  refine ⟨⟨t,h.1.2⟩,?_⟩
  change (v.map (k*·)).Perm (Sheet true (timesAll (Partner (k*timesAll r))) s)
  have z : v.Perm (Sheet true (timesAll r) s) := h.2
  have q := z.map (k*·)
  rw [show (Sheet true (timesAll r) s).map (k*·) = Sheet true (k*timesAll r) s from map_law k (timesAll r) s] at q
  rw [p]
  exact q

theorem multiply_law : MultiplyLaw := by
  intro v k w hk
  obtain ⟨r,s,e⟩ := w
  have h := amplify_law _ _ _ _ e hk
  obtain ⟨n,z⟩ := necessity_law _ _ _ e
  obtain ⟨g,b⟩ := necessity_law _ _ _ h
  have p := (companion (Nat.mul_pos hk (show 0<timesAll r from (from_office e).1.1))).1
  unfold eqN at n g
  unfold times at g
  unfold sameBag at z b
  refine ⟨⟨_,_,h⟩,?_,b.symm.trans z⟩
  rw [p,n] at g
  exact g.symm

theorem detached_law : DetachedLaw := by
  intro u v k p hk a
  obtain ⟨r,s,h⟩ := p
  have w : Works v := ⟨r,s,h.1,h.2.2⟩
  have e : MinimumCount u=ReadScale v := (cross_law _ _ _ _ h).1
  have z : MinimumCount u=ReadScale (Multiply k v) := (expose_law _ _ a).1
  change 1<k at hk
  have f : ReadScale (Multiply k v)=k*ReadScale v :=
    (multiply_law _ _ w (show 0<k by omega)).2.1
  have g : timesAll r=ReadScale v := (necessity_law r s v ⟨h.1,h.2.2⟩).1
  have y : 0<timesAll r := (width_law _ _ h.1).1.1
  have d := Nat.mul_lt_mul_of_pos_right hk (show 0<ReadScale v by omega)
  rw [Nat.one_mul] at d
  omega

end SecondPeak
