import LineItems

/-! A cap can make a locally indispensable list larger than a smallest list. -/
namespace EveryQuote
open RunNames LineItems

abbrev Mark := Nat → Bool
def eachMark (p : Mark → Prop) := ∀ v, p v
def times (a b : Nat) := a * b
def size : Nat → Mark → Nat
  | 0, _ => 0
  | t+1, v => size t v + (if v t then 1 else 0)

def Ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | t+1, k+1 => if t≤k then 1 else Ways t (k+1) + Ways t k

def card : Nat → Nat → Nat → Mark
  | 0, _, _, _ => false
  | _+1, 0, _, _ => false
  | t+1, k+1, i, x =>
    if t≤k then true else
    if i < Ways t (k+1) then
      if x=t then false else card t (k+1) i x
    else if x=t then true else card t k (i-Ways t (k+1)) x

def Sub : Nat → Mark → Mark → Prop :=
fun t a b => allN (fun x => implies (ltN x t)
  (implies (eqB (a x) lit) (eqB (b x) lit)))

def Support : Menu → Nat → Mark :=
fun d i x => notB (d i x)

def HitList : Nat → Nat → Menu → Mark → Prop :=
fun t m d a => someN (fun i => both (ltN i m) (Sub t a (Support d i)))

def Sole : Nat → Nat → Menu → Nat → Mark → Prop :=
fun t m d i a => both (Sub t a (Support d i))
  (allN (fun j => implies (ltN j m) (implies (Sub t a (Support d j)) (eqN i j))))

def Irreducible : Nat → Nat → Nat → Menu → Prop :=
fun t k m d => allN (fun i => implies (ltN i m)
  (someRead (fun a => both (leN (size t a) k) (Sole t m d i a))))

def Same : Nat → Nat → Nat → Menu → Nat → Menu → Prop :=
fun t k m d n e => eachMark (fun a => implies (leN (size t a) k)
  (iffP (HitList t m d a) (HitList t n e a)))

def Trim : Nat → Nat → Menu → Nat → Nat → Mark :=
fun t k e j b x => andB (card t k b x) (Support e j x)

def Ticket : Nat → Nat → Nat → Menu → Nat → Menu → Nat → Nat → Prop :=
fun t k m d n e i z => someN (fun j => someN (fun b =>
  both (ltN j n) (both (ltN b (Ways t k))
    (both (eqN z (addN (times j (Ways t k)) b)) (Sole t m d i (Trim t k e j b))))))

def Specialists : Nat → Nat → Menu :=
fun t k i x => notB (card t k i x)

def Generalist : Menu :=
fun _ _ => off

def Factor : Nat → Nat → Nat → Prop :=
fun t k b => allN (fun m => allMenu (fun d => allN (fun n => allMenu (fun e =>
  implies (Irreducible t k m d) (implies (Same t k m d n e) (leN m (times n b)))))))

def Others : Nat → Nat → Menu → Nat → Mark → Prop :=
fun t m d i a => someN (fun j => both (ltN j m)
  (both (neN j i) (Sub t a (Support d j))))

def EdgeLaw : Prop :=
both (allN (fun t => eqN (Ways t zero) one))
  (allN (fun t => allN (fun k => implies (leN t k) (eqN (Ways t k) one))))

def PascalLaw : Prop :=
allN (fun t => allN (fun k => implies (ltN k t)
  (eqN (Ways (successor t) (successor k)) (addN (Ways t (successor k)) (Ways t k)))))

def SizeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => implies (ltN b (Ways t k))
  (eqN (size t (card t k b)) (least t k)))))

def SpreadLaw : Prop :=
allN (fun t => allN (fun k => eachMark (fun a => implies (leN (size t a) k)
  (someN (fun b => both (ltN b (Ways t k)) (Sub t a (card t k b)))))))

def DistinctLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun c =>
  implies (ltN b (Ways t k)) (implies (ltN c (Ways t k))
    (implies (Sub t (card t k b) (card t k c)) (eqN b c)))))))

def AssignLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allN (fun n => allMenu (fun e =>
  implies (Irreducible t k m d) (implies (Same t k m d n e)
    (allN (fun i => implies (ltN i m) (someN (fun z =>
      both (ltN z (times n (Ways t k))) (Ticket t k m d n e i z))))))))))))

def UniqueLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allN (fun n => allMenu (fun e =>
  allN (fun i => allN (fun j => allN (fun z =>
    implies (ltN j m) (implies (Ticket t k m d n e i z)
      (implies (Ticket t k m d n e j z) (eqN i j))))))))))))

def BoundLaw : Prop :=
allN (fun t => allN (fun k => Factor t k (Ways t k)))

def SharpLaw : Prop :=
allN (fun t => allN (fun k =>
  both (Irreducible t k (Ways t k) (Specialists t k))
    (Same t k (Ways t k) (Specialists t k) one Generalist)))

def ExactLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b =>
  iffP (Factor t k b) (leN (Ways t k) b))))

def FullLaw : Prop :=
allN (fun t => allN (fun k =>
  implies (either (eqN k zero) (leN t k)) (Factor t k one)))

def PairsLaw : Prop :=
allN (fun t =>
  eqN (times two (Ways (successor (successor t)) two)) (times (successor t) (successor (successor t))))

def NextLaw : Prop :=
allN (fun t => allN (fun k => implies (ltN k t)
  (deny (Same t (successor k) (Ways t k) (Specialists t k) one Generalist))))

def DeleteLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d =>
  iffP (Irreducible t k m d) (allN (fun i => implies (ltN i m)
    (someRead (fun a => both (leN (size t a) k)
      (both (HitList t m d a) (deny (Others t m d i a)))))))))))

def WhenLaw : Prop :=
allN (fun t => allN (fun k =>
  iffP (Factor t k one) (either (eqN k zero) (leN t k))))

def ExampleLaw : Prop :=
both (eqN (Ways seventeen two) (times seventeen (power three)))
  (both (Irreducible seventeen two (Ways seventeen two) (Specialists seventeen two))
    (Same seventeen two (Ways seventeen two) (Specialists seventeen two) one Generalist))

private theorem monotone {t : Nat} {a b : Mark} (s : Sub t a b) : size t a ≤ size t b := by
  induction t with
  | zero => simp [size]
  | succ t ih =>
    have l := ih (fun x h => s x (Nat.lt_succ_of_lt h))
    have r : a t = true → b t = true := s t (Nat.lt_succ_self t)
    cases u : a t <;> cases v : b t <;> simp [size,u,v] <;> first | omega | simp [u,v] at r

private theorem same_bits {t : Nat} {a b : Mark} (s : Sub t a b) (n : size t b ≤ size t a) :
    ∀ x, x<t → a x=b x := by
  induction t with
  | zero => intro x h; omega
  | succ t ih =>
    have rest : Sub t a b := fun x h => s x (Nat.lt_succ_of_lt h)
    have l := monotone rest
    have r : a t = true → b t = true := s t (Nat.lt_succ_self t)
    have ab : a t=b t := by
      cases u : a t <;> cases v : b t <;> simp [size,u,v] at n r ⊢ <;> omega
    simp only [size,ab] at n
    intro x hx
    by_cases e : x=t
    · exact e.symm ▸ ab
    · exact ih rest (by omega) x (by omega)

private theorem equal_size {t : Nat} (a b : Mark) (h : ∀ x,x<t → a x=b x) :
    size t a=size t b := by
  apply Nat.le_antisymm
  · exact monotone fun x l u => Eq.trans (h x l).symm u
  · exact monotone fun x l u => Eq.trans (h x l) u

private theorem max_size (t : Nat) : size t (fun _ => true)=t := by
  induction t <;> simp_all [size]

private theorem nil_size (t : Nat) : size t (fun _ => false)=0 := by
  induction t <;> simp_all [size]

private theorem positive (t k : Nat) : 0<Ways t k := by
  induction t generalizing k with
  | zero => simp [Ways]
  | succ t ih =>
    cases k with
    | zero => simp [Ways]
    | succ k =>
      have := ih k
      rw [Ways]
      split <;> omega

theorem edge_law : EdgeLaw := by
  constructor
  · intro t; cases t <;> rfl
  · intro t k h
    change t≤k at h
    change Ways t k = 1
    cases t with
    | zero => rfl
    | succ t =>
      cases k with
      | zero => omega
      | succ k => simp [Ways, Nat.le_of_succ_le_succ h]

theorem pascal_law : PascalLaw := by
  intro t k h
  change k<t at h
  simp [eqN,successor,addN,Ways,Nat.not_le.mpr h]

private theorem left_card {t k i : Nat} (h : k<t) (u : i<Ways t (k+1)) :
    card (t+1) (k+1) i = fun x => if x=t then false else card t (k+1) i x := by
  funext x; simp [card,Nat.not_le.mpr h,u]

private theorem right_card {t k i : Nat} (h : k<t) (u : Ways t (k+1)≤i) :
    card (t+1) (k+1) i = fun x => if x=t then true else card t k (i-Ways t (k+1)) x := by
  funext x; simp [card,Nat.not_le.mpr h,Nat.not_lt.mpr u]

private theorem border (t : Nat) (p : Bool) (a : Mark) :
    size (t+1) (fun x => if x=t then p else a x) = size t a + (if p then 1 else 0) := by
  rw [size,equal_size _ a (by intro x h;simp [Nat.ne_of_lt h])]
  simp

theorem size_law : SizeLaw := by
  intro t
  suffices all : ∀ k i, i<Ways t k → size t (card t k i) = min t k from all
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro k i hi
    cases k with
    | zero =>
      have u : card (t+1) 0 i = fun _ => false := by funext; rfl
      rw [u,nil_size]; simp
    | succ k =>
      by_cases top : t≤k
      · have u : card (t+1) (k+1) i = fun _ => true := by funext; simp [card,top]
        rw [u,max_size];omega
      · have lt : k<t := by omega
        rw [Ways,ite_eq_right top] at hi
        by_cases low : i<Ways t (k+1)
        · rw [left_card lt low,border,ih _ _ low]
          simp only [Bool.false_eq_true,↓reduceIte];omega
        · rw [right_card lt (Nat.le_of_not_gt low),border,ih k _ (by omega)]
          simp only [↓reduceIte];omega

theorem spread_law : SpreadLaw := by
  intro t
  suffices all : ∀ k a, size t a≤k → ∃ b,b<Ways t k ∧ Sub t a (card t k b) from all
  induction t with
  | zero =>
    intro k a _
    exact ⟨0,positive _ _,fun x h => False.elim (Nat.not_lt_zero x h)⟩
  | succ t ih =>
    intro k a h
    cases k with
    | zero =>
      refine ⟨0,positive _ _,?_⟩
      have eq : ∀ x,x<t+1 → false=a x := same_bits
        (a:=fun _ => false) (fun _ _ u => Bool.noConfusion u) (by rw [nil_size];exact h)
      exact fun x l u => Bool.noConfusion (Eq.trans (eq x l) u)
    | succ k =>
      by_cases top : t≤k
      · refine ⟨0,positive _ _,?_⟩
        intro x _ _
        simp [eqB,lit,card,top]
      · have lt : k<t := by omega
        rw [size] at h
        rw [Ways,ite_eq_right top]
        cases u : a t with
        | false =>
          obtain ⟨i,b,s⟩ := ih (k+1) a (by omega)
          refine ⟨i,by omega,?_⟩
          rw [left_card lt b]
          intro x hx ok
          change x<t+1 at hx
          have diff : x≠t := by rintro rfl;exact Bool.noConfusion (Eq.trans u.symm ok)
          simp only [ite_eq_right diff]
          exact s x (by unfold ltN;omega) ok
        | true =>
          have : size t a ≤ k := by simp [u] at h;omega
          obtain ⟨i,b,s⟩ := ih k a this
          refine ⟨Ways t (k+1)+i,by omega,?_⟩
          rw [right_card lt (by omega),Nat.add_sub_cancel_left]
          intro x hx ok
          change x<t+1 at hx
          by_cases e : x=t
          · simp [eqB,lit,e]
          · simp only [ite_eq_right e]
            exact s x (by unfold ltN;omega) ok

private theorem inject {t k i j : Nat}
    (hi : i<Ways t k) (hj : j<Ways t k)
    (same : ∀ x,x<t → card t k i x=card t k j x) : i=j := by
  induction t generalizing i j k with
  | zero => simp [Ways] at hi hj;omega
  | succ t ih =>
    cases k with
    | zero => simp [Ways] at hi hj;omega
    | succ k =>
      by_cases top : t≤k
      · simp [Ways,top] at hi hj;omega
      · have lt : k<t := by omega
        rw [Ways,ite_eq_right top] at hi hj
        have boundary := same t (by omega)
        by_cases low : i<Ways t (k+1) <;> by_cases low' : j<Ways t (k+1)
        · rw [left_card lt low,left_card lt low'] at same
          exact ih low low' fun x l => by simpa [Nat.ne_of_lt l] using same x (by omega)
        · rw [left_card lt low,right_card lt (Nat.le_of_not_gt low')] at boundary
          simp at boundary
        · rw [right_card lt (Nat.le_of_not_gt low),left_card lt low'] at boundary
          simp at boundary
        · rw [right_card lt (Nat.le_of_not_gt low),right_card lt (Nat.le_of_not_gt low')] at same
          have reduced : i-Ways t (k+1)=j-Ways t (k+1) :=
            ih (k:=k) (by omega) (by omega) fun x l => by simpa [Nat.ne_of_lt l] using same x (by omega)
          omega

theorem distinct_law : DistinctLaw := by
  intro t k i j hi hj s
  apply inject hi hj
  apply same_bits s
  have a : size t (card t k i) = min t k := size_law t k i hi
  have b : size t (card t k j) = min t k := size_law t k j hj
  omega

private theorem follow {t : Nat} {a b c : Mark} (f : Sub t a b) (g : Sub t b c) :
    Sub t a c := fun x hx u => g x hx (f x hx u)

private theorem bound_slot {b w j n : Nat} (l : b<w) (h : j<n) : j*w+b<n*w := by
  have p := Nat.mul_le_mul_right w h
  rw [Nat.succ_mul] at p
  omega

theorem assign_law : AssignLaw := by
  intro t k m d n e essential same i hi
  obtain ⟨a,small,good,alone⟩ := essential i hi
  obtain ⟨j,hj,other⟩ := (same a small).mp ⟨i,hi,good⟩
  obtain ⟨b,hb,sub⟩ := spread_law t k a small
  have into : Sub t a (Trim t k e j b) := by
    intro x hx u
    have l : card t k b x = true := sub x hx u
    have r : Support e j x = true := other x hx u
    simp [eqB,lit,Trim,andB,l,r]
  have left : Sub t (Trim t k e j b) (card t k b) :=
    fun _ _ u => (Bool.and_eq_true _ _ |>.mp u).1
  have right : Sub t (Trim t k e j b) (Support e j) :=
    fun _ _ u => (Bool.and_eq_true _ _ |>.mp u).2
  have fits : size t (Trim t k e j b) ≤ k := by
    have l := monotone left
    have s : size t (card t k b) = min t k := size_law _ _ _ hb
    omega
  obtain ⟨p,hp,accepts⟩ := (same _ fits).mpr ⟨j,hj,right⟩
  have equal : i=p := alone _ hp (follow into accepts)
  subst p
  exact ⟨_,bound_slot hb hj,j,b,hj,hb,rfl,accepts,fun l hl pass => alone l hl (follow into pass)⟩

theorem unique_law : UniqueLaw := by
  rintro t k m d n e i j z hj ⟨a,b,_,hb,e1,_,sole⟩ ⟨x,y,_,hy,e2,ok,_⟩
  change z=a*Ways t k+b at e1
  change z=x*Ways t k+y at e2
  change b<Ways t k at hb
  change y<Ways t k at hy
  have ax : a=x := by
    rcases Nat.lt_trichotomy a x with h|h|h
    · have := bound_slot hb h; omega
    · exact h
    · have := bound_slot hy h; omega
  subst x
  have by' : b=y := by omega
  subst y
  exact sole _ hj ok

theorem bound_law : BoundLaw := by
  intro t k m d n e irr same
  have slots : ∀ i, ∃ z, i<m → z<n*Ways t k ∧ Ticket t k m d n e i z := by
    intro i
    by_cases h : i<m
    · obtain ⟨z,f⟩ := assign_law t k m d n e irr same i h
      exact ⟨z,fun _ => f⟩
    · exact ⟨0,fun l => False.elim (h l)⟩
  let f := fun i => Classical.choose (slots i)
  have ok : ∀ i, i<m → f i<n*Ways t k ∧ Ticket t k m d n e i (f i) :=
    fun i => Classical.choose_spec (slots i)
  apply (capacity_law m (n*Ways t k)).mp
  refine ⟨f,fun i hi => (ok i hi).1,(label_law m f).mpr ?_⟩
  intro i j hi hj eq
  change f i=f j at eq
  exact unique_law t k m d n e i j _ hj (ok i hi).2 (eq.symm ▸ (ok j hj).2)

private theorem supports (t k i : Nat) : Support (Specialists t k) i=card t k i := by
  funext x; simp [Support,Specialists,notB]

private theorem broad (t : Nat) (a : Mark) : HitList t 1 Generalist a :=
  ⟨0,Nat.zero_lt_succ _,fun _ _ _ => rfl⟩

theorem sharp_law : SharpLaw := by
  intro t k
  constructor
  · intro i hi
    refine ⟨card t k i,?_,?_,?_⟩
    · change size t (card t k i) ≤ k
      have l : size t (card t k i)=min t k := size_law _ _ _ hi
      omega
    · rw [supports]; exact fun _ _ a => a
    · intro j hj u
      rw [supports] at u
      exact distinct_law _ _ _ _ hi hj u
  · intro a l
    constructor
    · intro _; exact broad _ _
    · intro _
      obtain ⟨b,hb,s⟩ := spread_law t k a l
      exact ⟨b,hb,by rw [supports];exact s⟩

theorem exact_law : ExactLaw := by
  intro t k b
  constructor
  · intro f
    obtain ⟨irr,same⟩ := sharp_law t k
    have lower : Ways t k ≤ 1*b := f _ _ _ _ irr same
    rw [Nat.one_mul] at lower;exact lower
  · intro price m d n e irr same
    exact Nat.le_trans (bound_law _ _ _ _ _ _ irr same) (Nat.mul_le_mul_left n price)

theorem full_law : FullLaw := by
  intro t k h
  apply (exact_law t k one).mpr
  rcases h with e|l
  · change k=zero at e
    subst k
    exact Nat.le_of_eq (edge_law.1 t)
  · exact Nat.le_of_eq (edge_law.2 _ _ l)

private theorem singleton (t : Nat) : Ways (t+1) 1=t+1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u : Ways (t+1+1) 1=Ways (t+1) 1+Ways (t+1) 0 := pascal_law (t+1) 0 (Nat.zero_lt_succ t)
    rw [u,ih];rfl

theorem pairs_law : PairsLaw := by
  intro t
  change 2*Ways (t+2) 2=(t+1)*(t+2)
  induction t with
  | zero => rfl
  | succ t ih =>
    have u : Ways (t+2+1) 2=Ways (t+2) 2+Ways (t+2) 1 := pascal_law (t+2) 1 (show 1<t+2 by omega)
    rw [u,Nat.mul_add,ih,singleton (t+1)]
    have id : ∀ n : Nat, (n+1)*(n+2)+2*(n+2) = (n+2)*(n+3) := by
      intro n
      rw [← Nat.add_mul, Nat.mul_comm]
    exact id t

theorem next_law : NextLaw := by
  intro t k l eq
  have h : k<t := l
  let a := card t (k+1) 0
  have big : size t a = min t (k+1) := size_law t (k+1) 0 (positive _ _)
  obtain ⟨i,hi,s⟩ := (eq a (show size t a≤k+1 by omega)).mpr (broad t a)
  rw [supports] at s
  have c := monotone s
  have u : size t (card t k i)=min t k := size_law _ _ _ hi
  omega

theorem delete_law : DeleteLaw := by
  intro t k m d
  constructor
  · intro irr i hi
    obtain ⟨a,l,matched,single⟩ := irr i hi
    refine ⟨a,l,⟨i,hi,matched⟩,?_⟩
    rintro ⟨j,hj,ne,other⟩
    exact ne (Eq.symm (single j hj other))
  · intro lost i hi
    obtain ⟨a,l,⟨j,hj,pass⟩,no⟩ := lost i hi
    have eq : j=i := by
      apply Classical.byContradiction
      intro h
      exact no ⟨j,hj,h,pass⟩
    subst j
    refine ⟨a,l,pass,?_⟩
    intro p hp yes
    exact Eq.symm (Classical.byContradiction (fun h => no ⟨p,hp,h,yes⟩))

theorem when_law : WhenLaw := by
  intro t k
  refine ⟨?_,full_law t k⟩
  intro h
  have lim : Ways t k ≤ 1 := (exact_law _ _ _).mp h
  change k=0 ∨ t≤k
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    cases t with
    | zero => omega
    | succ t =>
      by_cases top : t≤k
      · omega
      · rw [Ways,ite_eq_right top] at lim
        have u := positive t k
        have v := positive t (k+1)
        omega

theorem example_law : ExampleLaw := by
  exact ⟨rfl,sharp_law seventeen two⟩

end EveryQuote
