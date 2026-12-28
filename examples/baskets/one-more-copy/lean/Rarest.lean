import WarningFile

/-! When does one extra copy remove a warning? False targets 2. True targets 7. -/
namespace Rarest
open RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile

def AtType : View → Nat → Mark :=
fun w x i => sameN (w i) (successor x)

def Multiplicity : Nat → View → Nat → Nat :=
fun n w x => size n (AtType w x)

def Present : Nat → Nat → View → Nat → Prop :=
fun k n w x => both (ltN x k) (ltN zero (Multiplicity n w x))

def Exposed : Nat → Nat → View → Mark → Nat → Prop :=
fun k n w l x => both (Present k n w x) (eqB (Skip n w l x) lit)

def Secure : View → Mark → Nat → Mark :=
fun w l x i => orB (l i) (AtType w x i)

def AllowOpen : View → Bool → Nat → Mark :=
fun w h x i => andB (notB (AtType w x i)) (orB h (Good w i))

def Alarm : Bool → Nat :=
fun h => choose h Seven two

def Charge : Nat → View → Bool → Nat → Nat :=
fun n w h x => addN (Multiplicity n w x) (choose h zero (Bad n w))

def Limit : Nat → View → Bool → Nat → Prop :=
fun n w h p => both (leN p n) (implies (eqB h lit) (ltN p (Bad n w)))

def Route : Nat → Nat → View → Bool → Nat → Nat → Prop :=
fun k n w h x p => both (Present k n w x)
   (both (leN (Charge n w h x) p) (both (leN p (Missing k n w)) (Limit n w h p)))

def Band : Nat → Nat → View → Bool → Nat → Prop :=
fun k n w h p => someN (fun x => Route k n w h x p)

def Within : Nat → Nat → View → Bool → Nat → Nat → Prop :=
fun k n w h p a => someRead (fun l => someN (fun i => someN (fun j =>
  both (Run k n w lit (Alarm h) l i j) (both (leN i p) (leN j a)))))

def Mix : Nat → Nat → View → Bool → Nat → Nat → Prop :=
fun k n w h p a => someRead (fun l => Run k n w lit (Alarm h) l p a)

def PossibleKind : Nat → Nat → View → Bool → Nat → Prop :=
fun k n w h x => Route k n w h x (Charge n w h x)

def Lightest : Nat → Nat → View → Nat → Prop :=
fun k n w x => both (Present k n w x)
  (allN (fun y => implies (Present k n w y) (leN (Multiplicity n w x) (Multiplicity n w y))))

def Qualifies : Nat → Nat → View → Nat → Prop :=
fun k n w x => both (Present k n w x)
   (both (ltN (Multiplicity n w x) (Bad n w))
    (leN (addN (Multiplicity n w x) (Bad n w)) (Missing k n w)))

def AllClear : Nat → Nat → View → Prop :=
fun k n w => both (Stock k n w) (someN (fun x => Qualifies k n w x))

def DoubleCopy : View :=
fun i => choose (below i two) zero (choose (below i four) one five)

def Ceiling : Nat → Nat → View → Bool → Nat :=
fun k n w h => least (Missing k n w) (choose h (minus (Bad n w) one) n)

def Spend : Nat → Nat → View → Bool → Nat → Nat :=
fun k n w h p => least p (Ceiling k n w h)

def CountLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x =>
  iffP (Present k n w x) (both (ltN x k) (eqB (Skip n w AllSlots x) off))))))

def ExposeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  iffP (ltN (Missing k n w) (Gaps k n w l))
    (someN (fun x => Exposed k n w l x))))))

def SecureLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun x =>
  implies (Exposed k n w l x)
   (both (eqN (Free n l) (addN (Multiplicity n w x) (Free n (Secure w l x))))
    (both (eqN (Gaps k n w l) (successor (Gaps k n w (Secure w l x))))
     (eqB (Blocked n w l) (Blocked n w (Secure w l x))))))))))

def SpaceLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun x =>
  implies (Exposed k n w l x)
   (leN (addN (Gaps k n w l) (Charge n w (Blocked n w l) x))
     (successor (addN (Free n l) (Missing k n w)))))))))

def SourceLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => eachMark (fun l => allN (fun p => allN (fun a =>
  implies (Run k n w lit (Alarm h) l p a)
   (both (someN (fun x => Exposed k n w l x))
    (both (leN (Missing k n w) (addN p a)) (Limit n w h p))))))))))

def ChargeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => eachMark (fun l => allN (fun p => allN (fun a => allN (fun x =>
  implies (Run k n w lit (Alarm h) l p a)
   (implies (Exposed k n w l x)
     (Route k n w h x (least p (Missing k n w))))))))))))

def OpenLaw : Prop :=
allN (fun n => allMap (fun w => allB (fun h => allN (fun x =>
  eqN (Free n (AllowOpen w h x)) (Charge n w h x)))))

def BuildLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => allN (fun x => allN (fun p =>
  implies (Route k n w h x p)
   (someRead (fun l => both (Run k n w lit (Alarm h) l p (minus (Missing k n w) p))
     (both (Exposed k n w l x) (eqN (Free n l) p))))))))))

def BandLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => allN (fun p => allN (fun a =>
  iffP (both (Mix k n w h p a) (eqN (addN p a) (Missing k n w)))
    (both (Band k n w h p) (eqN (addN p a) (Missing k n w)))))))))

def WithinLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => allN (fun p => allN (fun a =>
  iffP (Within k n w h p a)
    (someN (fun i => both (Band k n w h i) (both (leN i p) (leN (Missing k n w) (addN i a)))))))))))

def ReachLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h =>
  iffP (Reach k n w lit (Alarm h)) (someN (fun x => PossibleKind k n w h x))))))

def SevenLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (Reach k n w lit Seven)
    (someN (fun x => both (Present k n w x)
     (both (ltN (Multiplicity n w x) (Bad n w)) (leN (Multiplicity n w x) (Missing k n w))))))))

def TwoLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (Reach k n w lit two)
    (someN (fun x => both (Present k n w x)
     (leN (addN (Multiplicity n w x) (Bad n w)) (Missing k n w)))))))

def NineLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (Reach k n w lit Nine)
   (both (ltN zero (Bad n w)) (both (ltN (Bad n w) (Missing k n w))
      (leN (addN (addN k (Bad n w)) two) (addN n (Missing k n w))))))))

def FullLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (EveryCode k n w lit) (AllClear k n w))))

def RareLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h => allN (fun p =>
  implies (Lightest k n w x) (iffP (Band k n w h p) (Route k n w h x p))))))))

def FloorLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h =>
  implies (Lightest k n w x) (implies (Reach k n w lit (Alarm h))
   (both (Mix k n w h (Charge n w h x) (minus (Missing k n w) (Charge n w h x)))
     (allN (fun p => allN (fun a => implies (Mix k n w h p a) (leN (Charge n w h x) p)))))))))))

def RarestLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x =>
  implies (Lightest k n w x)
    (iffP (EveryCode k n w lit) (both (Stock k n w) (Qualifies k n w x)))))))

def ExistLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (ltN (Missing k n w) k)
   (someN (fun x => Lightest k n w x)))))

def IntervalLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h => allN (fun p =>
  implies (Lightest k n w x)
   (iffP (Band k n w h p)
      (both (leN (Charge n w h x) p) (leN p (Ceiling k n w h))))))))))

def BudgetLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h => allN (fun p => allN (fun a =>
  implies (Lightest k n w x)
   (iffP (Within k n w h p a)
       (both (leN (Charge n w h x) (Spend k n w h p))
             (leN (Missing k n w) (addN (Spend k n w h p) a)))))))))))

def EmptyLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  implies (eqN (Missing k n w) k)
   (allB (fun h => deny (Reach k n w lit (Alarm h)))))))

def ExampleLaw : Prop :=
both (EveryCode four five (OneWitness four) lit)
    (both (EveryCode four five DoubleCopy off)
      (both (deny (Reach four five DoubleCopy lit two)) (deny (Reach four five DoubleCopy lit Seven))))

private theorem any_ok (n : Nat) (p : Mark) :
    anyIndex n p=true ↔ ∃j,j<n ∧ p j=true := by
  induction n with
  | zero => simp [anyIndex]
  | succ n ih =>
    rw [anyIndex,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,h,on⟩|on)
      · exact ⟨j,by omega,on⟩
      · exact ⟨n,by omega,on⟩
    · rintro ⟨j,h,on⟩
      by_cases e : j=n
      · subst j;exact Or.inr on
      · exact Or.inl ⟨j,by omega,on⟩

private theorem subset_size {n s t} (g : EveryQuote.Sub n s t) : size n s ≤ size n t := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have rest := ih (fun i l => g i (Nat.lt_succ_of_lt l))
    have now : s n=true → t n=true := g n (Nat.lt_succ_self _)
    cases a : s n <;> cases b : t n <;> simp [size,a,b] at now ⊢ <;> omega

private theorem bounded (n : Nat) (s : Mark) : size n s ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [size];split <;> omega

private theorem sizes (n : Nat) (p q : Mark) (eq : ∀i,i<n → p i=q i) : size n p=size n q :=
  Nat.le_antisymm (subset_size fun i l v => Eq.trans (eq i l).symm v)
    (subset_size fun i l v => Eq.trans (eq i l) v)

private theorem skip_mono {n w s t} (g : EveryQuote.Sub n s t) (x : Nat)
    (no : Skip n w t x=true) : Skip n w s x=true := by
  cases h : Skip n w s x with
  | true => rfl
  | false =>
    obtain ⟨i,e,b,c⟩ := (missing_law _ _ _ _).mp h
    have z : Skip n w t x=false := (missing_law _ _ _ _).mpr ⟨i,e,g i e b,c⟩
    exact Bool.noConfusion (no.symm.trans z)

private theorem diff {n s t} (g : EveryQuote.Sub n t s) :
    size n (fun i => s i && !t i) + size n t = size n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have first := ih (fun i l => g i (Nat.lt_succ_of_lt l))
    have last : t n=true → s n=true := g n (Nat.lt_succ_self _)
    cases a : s n <;> cases b : t n <;> simp [size,a,b] at last ⊢ <;> omega

private theorem mono {i n : Nat} {s : Mark} (h : i ≤ n) : size i s≤size n s := by
  induction n with
  | zero => have e : i=0 := by omega
            subst i;exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i=n+1
    · subst i;exact Nat.le_refl _
    · have y := ih (by omega);simp only [size];omega

private theorem rank_lt {i n : Nat} {s : Mark} (l : i<n) (yes : s i=true) :
    size i s<size n s := by
  have v : size (i+1) s ≤ size n s := mono l
  rw [size,yes] at v
  exact v

private theorem nonzero {n s} : 0<size n s ↔ ∃i,i<n ∧ s i=true := by
  constructor
  · intro p
    induction n with
    | zero => exact False.elim (Nat.lt_irrefl _ p)
    | succ n ih =>
      rw [size] at p
      cases e : s n with
      | true => exact ⟨n,Nat.lt_succ_self n,e⟩
      | false =>
        simp [e] at p
        obtain ⟨i,l,y⟩ := ih p
        exact ⟨i,by omega,y⟩
  · rintro ⟨i,l,y⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (rank_lt l y)

private theorem at_iff {w x i} : AtType w x i=true ↔ w i=x+1 := by
  exact decide_eq_true_iff

theorem count_law : CountLaw := by
  intro k n w x
  constructor
  · rintro ⟨h,y⟩
    obtain ⟨i,g,v⟩ := nonzero.mp y
    exact ⟨h,(missing_law _ _ _ _).mpr ⟨i,g,rfl,at_iff.mp v⟩⟩
  · rintro ⟨h,y⟩
    obtain ⟨i,g,_,v⟩ := (missing_law _ _ _ _).mp y
    exact ⟨h,nonzero.mpr ⟨i,g,at_iff.mpr v⟩⟩

theorem expose_law : ExposeLaw := by
  intro k n w l
  let gap := Skip n w l
  let old := Skip n w AllSlots
  have sub : EveryQuote.Sub k old gap :=
    fun x _ y => skip_mono (fun _ _ _ => rfl) x y
  have cnt := diff sub
  change size k old<size k gap ↔ _
  constructor
  · intro gt
    have pos : 0<size k (fun x => gap x && !old x) := by omega
    obtain ⟨x,h,y⟩ := nonzero.mp pos
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp y
    have z : old x=false := by simpa using b
    exact ⟨x,(count_law k n w x).mpr ⟨h,z⟩,a⟩
  · rintro ⟨x,p,y⟩
    obtain ⟨h,v⟩ := (count_law _ _ _ _).mp p
    have z : old x=false := v
    have pos : 0<size k (fun a => gap a && !old a) :=
      nonzero.mpr ⟨x,h,(Bool.and_eq_true _ _).mpr ⟨y,by simp [z]⟩⟩
    omega

private theorem unseen {n w x l} (e : Skip n w l x=true) {i} (g : i<n)
    (v : AtType w x i=true) : l i=false := by
  cases y : l i with
  | false => rfl
  | true =>
    have h : Skip n w l x=false := (missing_law _ _ _ _).mpr ⟨i,g,y,at_iff.mp v⟩
    exact Bool.noConfusion (h.symm.trans e)

private theorem union_size {s t : Mark} {n : Nat} (h : ∀i,i<n → t i=true → s i=false) :
    size n (fun i => s i || t i)=size n s+size n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have q := ih (fun i l => h i (by omega))
    have v := h n (Nat.lt_succ_self _)
    cases x : s n <;> cases y : t n <;> simp [size,x,y] at v ⊢ <;> omega

private theorem toggle_size {n i : Nat} {l : Mark} (p : i<n) (e : l i=false) :
    size n (Tighten l i)=size n l+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases y : i=n
    · subst i
      have same : size n (Tighten l n)=size n l := by
        apply sizes;intro x r; simp [Tighten,orB,sameN,show n≠x by omega]
      simp [size,same,Tighten,sameN,orB,e]
    · have same : Tighten l i n=l n := by simp [Tighten,orB,sameN,y]
      have step := ih (by omega)
      rw [size,size,same,step];omega

private theorem mark_at {n w l x y} (ne : y≠x) :
    Skip n w (Secure w l x) y=Skip n w l y := by
  have same : Skip n w (Secure w l x) y=false ↔ Skip n w l y=false := by
    constructor
    · intro yes
      obtain ⟨i,g,v,e⟩ := (missing_law _ _ _ _).mp yes
      rcases (Bool.or_eq_true _ _).mp v with a|a
      · exact (missing_law _ _ _ _).mpr ⟨i,g,a,e⟩
      · have b := at_iff.mp a
        change w i=y+1 at e;omega
    · intro yes
      obtain ⟨i,g,v,e⟩ := (missing_law _ _ _ _).mp yes
      exact (missing_law _ _ _ _).mpr ⟨i,g,(Bool.or_eq_true _ _).mpr (Or.inl v),e⟩
  cases a : Skip n w (Secure w l x) y <;> cases b : Skip n w l y <;> simp [a,b] at same ⊢

private theorem has_type {k n w x} (p : Present k n w x) :
    Skip n w AllSlots x=false := ((count_law k n w x).mp p).2

theorem secure_law : SecureLaw := by
  rintro k n w l x ⟨p,on⟩
  have inc : size n (Secure w l x)=size n l+Multiplicity n w x :=
    union_size (s:=l) (t:=AtType w x) (fun _ g v => unseen on g v)
  have bound := bounded n (Secure w l x)
  have b : Skip n w (Secure w l x) x=false := by
    obtain ⟨i,g,_,t⟩ := (missing_law _ _ _ _).mp (has_type p)
    exact (missing_law _ _ _ _).mpr ⟨i,g,(Bool.or_eq_true _ _).mpr (Or.inr (at_iff.mpr t)),t⟩
  have m : Gaps k n w l=size k (Tighten (Skip n w (Secure w l x)) x) := by
    apply sizes
    intro i _
    by_cases e : i=x
    · subst i;change Skip n w l x=true at on;simp [Tighten,orB,sameN,on]
    · rw [Tighten,mark_at e]
      simp [orB,sameN,Ne.symm e]
  refine ⟨by unfold eqN Free addN minus;omega,Eq.trans m (toggle_size p.1 b),?_⟩
  apply Bool.eq_iff_iff.mpr
  unfold Blocked
  rw [any_ok,any_ok]
  constructor
  · rintro ⟨i,g,y⟩
    obtain ⟨u,e⟩ := (Bool.and_eq_true _ _).mp y
    exact ⟨i,g,(Bool.and_eq_true _ _).mpr ⟨(Bool.or_eq_true _ _).mpr (Or.inl u),e⟩⟩
  · rintro ⟨i,g,y⟩
    obtain ⟨u,e⟩ := (Bool.and_eq_true _ _).mp y
    rcases (Bool.or_eq_true _ _).mp u with z|z
    · exact ⟨i,g,(Bool.and_eq_true _ _).mpr ⟨z,e⟩⟩
    · have a := at_iff.mp z
      have f : w i=0 := of_decide_eq_true e
      omega

theorem space_law : SpaceLaw := by
  intro k n w l x p
  obtain ⟨step,one,same⟩ := secure_law k n w l x p
  change Free n l=Multiplicity n w x+Free n (Secure w l x) at step
  change Gaps k n w l=Gaps k n w (Secure w l x)+1 at one
  cases hit : Blocked n w l with
  | true =>
    have y : Gaps k n w (Secure w l x)≤Free n (Secure w l x)+Missing k n w := gap_law _ _ _ _
    change Gaps k n w l+(Multiplicity n w x+0)≤Free n l+Missing k n w+1
    omega
  | false =>
    have safe := (block_law _ _ _).mp (Eq.trans (Eq.symm same) hit)
    have y : Gaps k n w (Secure w l x)+Bad n w≤Free n (Secure w l x)+Missing k n w :=
      room_law _ _ _ _ safe
    change Gaps k n w l+(Multiplicity n w x+Bad n w)≤Free n l+Missing k n w+1
    omega

private theorem signals {k n w h l p a}
    (r : Run k n w lit (Alarm h) l p a) :
    Blocked n w l=h ∧ Free n l+a<Gaps k n w l ∧ (p<Bad n w ↔ h=true) ∧
    Missing k n w≤p+a := by
  have eq : Alarm h=Pack h lit h off := by cases h <;> rfl
  obtain ⟨b,x,y,z⟩ := (decode_law k n w l p a h lit h off).mp (Eq.trans r.2 eq)
  have s : p<Bad n w ↔ h=true := by rw [← (show decide (p<Bad n w)=h from y)];exact decide_eq_true_iff.symm
  exact ⟨b,of_decide_eq_true x,s,Nat.le_of_not_lt (of_decide_eq_false z)⟩

theorem source_law : SourceLaw := by
  intro k n w h l p a r
  obtain ⟨_,space,short,total⟩ := signals r
  have cap : p≤Free n l := r.1.2.2 rfl
  exact ⟨(expose_law _ _ _ _).mp (show Missing k n w<Gaps k n w l by omega),total,
    r.1.1,short.mpr⟩

theorem charge_law : ChargeLaw := by
  intro k n w h l p a x r y
  obtain ⟨same,space,_,total⟩ := signals r
  have lower : Gaps k n w l+Charge n w (Blocked n w l) x≤Free n l+Missing k n w+1 :=
    space_law k n w l x y
  rw [same] at lower
  have pn : p≤n := r.1.1
  have cap : p≤Free n l := r.1.2.2 rfl
  unfold Route Limit both leN least
  exact ⟨y.1,by omega,by omega,by omega,fun e => Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
    ((source_law k n w h l p a r).2.2.2 e)⟩

private theorem free_count (n l) : Free n l=size n (fun i => !l i) := by
  have eq : ∀m,size m (fun i => !l i)+size m l=m := by
    intro m;induction m with
    | zero => rfl
    | succ m ih => cases h : l m <;> simp [size,h] <;> omega
  have y := eq n;unfold Free minus;omega

theorem open_law : OpenLaw := by
  intro n w h x
  have apart : ∀i,i<n → Wrong w i=true → AtType w x i=false := by
    intro i _ bad
    have e : w i=0 := of_decide_eq_true bad
    simp [AtType,sameN,successor,e]
  have union := union_size apart
  unfold eqN Charge Multiplicity
  rw [free_count]
  cases h with
  | false =>
    apply Eq.trans _ union
    apply sizes
    intro i _
    change (!( !(AtType w x i) && (false || !Wrong w i)))=(AtType w x i || Wrong w i)
    cases AtType w x i <;> cases Wrong w i <;> rfl
  | true =>
    change size n _=size n (AtType w x)+0
    rw [Nat.add_zero]
    apply sizes
    intro i _
    simp [AllowOpen,andB,notB,orB]

private def initial (s : Mark) (c i : Nat) := s i && decide (size i s<c)

private theorem initial_count (s : Mark) (c n : Nat) : size n (initial s c) = min c (size n s) := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    simp only [size,ih]
    cases h : s n <;> by_cases p : size n s<c <;> simp [initial,h,p] <;> omega

private theorem score_at {k n w l p a h d f g}
    (v : Blocked n w l=h)
    (x : (Free n l+a<Gaps k n w l) ↔ d=true)
    (y : (p<Bad n w) ↔ f=true)
    (z : (p+a<Missing k n w) ↔ g=true) :
    Score k n w l p a=Pack h d f g := by
  apply (decode_law _ _ _ _ _ _ _ _ _ _).mpr
  exact ⟨v,Bool.eq_iff_iff.mpr (Iff.trans decide_eq_true_iff x),
    Bool.eq_iff_iff.mpr (Iff.trans decide_eq_true_iff y),
    Bool.eq_iff_iff.mpr (Iff.trans decide_eq_true_iff z)⟩

private theorem pick {n p : Nat} {t : Mark} (l : Free n t≤p) (g : p≤n) :
    ∃v,EveryQuote.Sub n v t ∧ Free n v=p := by
  let v := initial t (n-p)
  refine ⟨v,fun _ _ x => ((Bool.and_eq_true _ _).mp x).1,?_⟩
  change n-size n (initial t (n-p))=p
  rw [initial_count];unfold Free minus at l;omega

private theorem open_skip (n w h x) : Skip n w (AllowOpen w h x) x=true := by
  cases e : Skip n w (AllowOpen w h x) x with
  | true => rfl
  | false =>
    obtain ⟨i,_,a,b⟩ := (missing_law _ _ _ _).mp e
    have on := at_iff.mpr (show w i=x+1 from b)
    have y := ((Bool.and_eq_true _ _).mp a).1
    change (!AtType w x i)=true at y
    simp [on] at y

private theorem open_flag {n w l h x p} (s : EveryQuote.Sub n l (AllowOpen w h x))
    (free : Free n l=p) (limit : Limit n w h p) : Blocked n w l=h := by
  cases h with
  | false =>
    apply (block_law _ _ _).mpr
    intro i g on
    exact ((Bool.and_eq_true _ _).mp (s i g on)).2
  | true =>
    cases e : Blocked n w l with
    | true => rfl
    | false =>
      have safe := (block_law _ _ _).mp e
      have b : 0+Bad n w≤Free n l+0 := room_law 0 n w l safe
      have c : p<Bad n w := limit.2 rfl
      omega

theorem build_law : BuildLaw := by
  rintro k n w h x p ⟨present,affordable,m,limit⟩
  have budget : Free n (AllowOpen w h x)≤p :=
    Nat.le_trans (Nat.le_of_eq (open_law n w h x)) affordable
  obtain ⟨l,sub,free⟩ := pick budget limit.1
  have v := open_flag sub free limit
  have exposed : Exposed k n w l x := ⟨present,skip_mono sub x (open_skip _ _ _ _)⟩
  have gap : Missing k n w<Gaps k n w l := (expose_law _ _ _ _).mpr ⟨x,exposed⟩
  have bound : Missing k n w≤k := bounded k _
  change p≤Missing k n w at m
  refine ⟨l,⟨⟨limit.1,by unfold leN minus;omega,fun _ => Nat.le_of_eq free.symm⟩,?_⟩,exposed,free⟩
  have cond : p<Bad n w ↔ h=true := by
    refine ⟨?_,limit.2⟩
    cases h with
    | true => exact fun _ => rfl
    | false =>
      change Multiplicity n w x+Bad n w≤p at affordable
      omega
  have eq : Alarm h=Pack h true h false := by cases h <;> rfl
  unfold eqN minus;rw [eq]
  apply score_at v
  · simp;omega
  · exact cond
  · simp;omega

theorem band_law : BandLaw := by
  intro k n w h p a
  constructor
  · rintro ⟨⟨l,r⟩,e⟩
    obtain ⟨⟨x,y⟩,_⟩ := source_law _ _ _ _ _ _ _ r
    have q := charge_law _ _ _ _ _ _ _ _ r y
    have p1 : p≤Missing k n w := by unfold eqN addN at e;omega
    unfold least at q;rw [Nat.min_eq_left p1] at q
    exact ⟨⟨x,q⟩,e⟩
  · rintro ⟨⟨x,t⟩,e⟩
    obtain ⟨l,r,_⟩ := build_law _ _ _ _ _ _ t
    have z : minus (Missing k n w) p=a := by unfold minus;unfold eqN addN at e;omega
    rw [z] at r;exact ⟨⟨l,r⟩,e⟩

theorem within_law : WithinLaw := by
  intro k n w h p a
  constructor
  · rintro ⟨l,i,j,r,s,t⟩
    obtain ⟨⟨x,e⟩,total,_⟩ := source_law _ _ _ _ _ _ _ r
    unfold leN addN at total
    unfold leN at s t
    refine ⟨least i (Missing k n w),⟨x,charge_law _ _ _ _ _ _ _ _ r e⟩,?_,?_⟩
    · unfold leN least;omega
    · unfold leN addN least;omega
  · rintro ⟨i,⟨x,chosen⟩,small,enough⟩
    obtain ⟨l,r,_⟩ := build_law _ _ _ _ _ _ chosen
    exact ⟨l,_,_,r,small,by unfold leN addN at enough;unfold leN minus;omega⟩

private theorem cheaper {k n w h y p x} (r : Route k n w h y p)
    (v : Present k n w x) (e : Multiplicity n w x≤Multiplicity n w y) :
    Route k n w h x p :=
  ⟨v,Nat.le_trans (Nat.add_le_add_right e _) r.2.1,r.2.2⟩

private theorem improve {k n w h x p} (r : Route k n w h x p) : PossibleKind k n w h x := by
  obtain ⟨v,c,m,a,b⟩ := r
  exact ⟨v,Nat.le_refl _,Nat.le_trans c m,Nat.le_trans c a,fun e => Nat.lt_of_le_of_lt c (b e)⟩

theorem reach_law : ReachLaw := by
  intro k n w h
  constructor
  · rintro ⟨l,p,a,r⟩
    obtain ⟨⟨x,e⟩,_⟩ := source_law _ _ _ _ _ _ _ r
    exact ⟨x,improve (charge_law _ _ _ _ _ _ _ _ r e)⟩
  · rintro ⟨x,r⟩
    obtain ⟨l,v,_⟩ := build_law _ _ _ _ _ _ r
    exact ⟨l,_,_,v⟩

private theorem possible_seven (k n w x) : PossibleKind k n w true x ↔
    Present k n w x ∧ Multiplicity n w x<Bad n w ∧ Multiplicity n w x≤Missing k n w := by
  constructor
  · rintro ⟨p,_,g,_,f⟩
    exact ⟨p,f rfl,g⟩
  · rintro ⟨p,f,g⟩
    exact ⟨p,Nat.le_refl _,g,bounded n _,fun _ => f⟩

theorem seven_law : SevenLaw := by
  intro k n w
  apply Iff.trans (reach_law k n w true)
  exact exists_congr (fun x => possible_seven k n w x)

private theorem possible_two (k n w x) : PossibleKind k n w false x ↔
    Present k n w x ∧ Multiplicity n w x+Bad n w≤Missing k n w := by
  constructor
  · rintro ⟨p,_,g,_⟩
    exact ⟨p,g⟩
  · rintro ⟨p,g⟩
    have v : Charge n w false x≤n := by
      rw [← (show Free n (AllowOpen w false x)=Charge n w false x from open_law _ _ _ _)]
      exact Nat.sub_le _ _
    exact ⟨p,Nat.le_refl _,g,v,fun e => Bool.noConfusion (show false=true from e)⟩

theorem two_law : TwoLaw := by
  intro k n w
  apply Iff.trans (reach_law k n w false)
  exact exists_congr (fun x => possible_two k n w x)

private theorem no_lock (n w) : Blocked n w NoLock=false :=
  (block_law _ _ _).mpr (fun _ _ v => Bool.noConfusion (show false=true from v))

private theorem n_free (n : Nat) : Free n NoLock=n := by
  have z : size n NoLock=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [size,ih];rfl
  unfold Free minus;rw [z,Nat.sub_zero]

theorem nine_law : NineLaw := by
  intro k n w
  constructor
  · intro yes
    refine ⟨?_,WarningFile.nine_law _ _ _ _ yes⟩
    obtain ⟨l,p,a,_,s⟩ := yes
    have b := ((decode_law k n w l p a lit off off lit).mp s).1
    obtain ⟨i,l,g⟩ := (any_ok _ _).mp b
    exact nonzero.mpr ⟨i,l,((Bool.and_eq_true _ _).mp g).2⟩
  · rintro ⟨pos,short,space⟩
    obtain ⟨i,l,v⟩ := nonzero.mp pos
    have z : w i=0 := of_decide_eq_true v
    obtain ⟨veto,inc,_⟩ := tighten_law k n w NoLock i l z (no_lock _ _)
    have slots : Free n (Tighten NoLock i)+1=n := Eq.trans (Eq.symm inc) (n_free _)
    have g : Gaps k n w (Tighten NoLock i)≤k := bounded k _
    have m : Missing k n w≤k := bounded k _
    change Bad n w<Missing k n w at short
    change k+Bad n w+2≤n+Missing k n w at space
    refine ⟨Tighten NoLock i,Bad n w,Missing k n w-Bad n w-1,⟨bounded _ _,?_,?_⟩,?_⟩
    · unfold leN;omega
    · intro _;unfold leN;omega
    · exact score_at (h:=true) (d:=false) (f:=false) (g:=true) veto
        (by simp;omega) (by simp) (by simp;omega)

theorem full_law : FullLaw := by
  intro k n w
  constructor
  · intro all
    obtain ⟨twoYes,sevenYes,nineYes⟩ := (gate_law _ _ _ _).mp all
    have stock : Stock k n w :=
      ⟨WarningFile.seven_law _ _ _ _ sevenYes,WarningFile.nine_law _ _ _ _ nineYes⟩
    obtain ⟨x,u,r⟩ := (two_law _ _ _).mp twoYes
    obtain ⟨y,v,s,_⟩ := (seven_law _ _ _).mp sevenYes
    refine ⟨stock,?_⟩
    change Multiplicity n w x+Bad n w≤Missing k n w at r
    change Multiplicity n w y<Bad n w at s
    by_cases e : Multiplicity n w x≤Multiplicity n w y
    · exact ⟨x,u,Nat.lt_of_le_of_lt e s,r⟩
    · exact ⟨y,v,s,show Multiplicity n w y+Bad n w≤Missing k n w by omega⟩
  · rintro ⟨⟨b,m,r⟩,x,v,h,g⟩
    apply (gate_law _ _ _ _).mpr
    exact ⟨(two_law _ _ _).mpr ⟨x,v,g⟩,
      (seven_law _ _ _).mpr ⟨x,v,h,Nat.le_trans (Nat.le_add_right _ _) g⟩,
      (nine_law _ _ _).mpr ⟨Nat.lt_of_lt_of_le (by decide : 0<2) b,m,r⟩⟩

theorem rare_law : RareLaw := by
  intro k n w x h p light
  exact ⟨fun ⟨y,r⟩ => cheaper r light.1 (light.2 y r.1),fun r => ⟨x,r⟩⟩

theorem floor_law : FloorLaw := by
  intro k n w x h light yes
  obtain ⟨y,t⟩ := (reach_law _ _ _ _).mp yes
  have choice := improve (cheaper t light.1 (light.2 y t.1))
  obtain ⟨l,r,_⟩ := build_law _ _ _ _ _ _ choice
  refine ⟨⟨l,r⟩,?_⟩
  rintro p a ⟨u,g⟩
  obtain ⟨⟨z,e⟩,_⟩ := source_law _ _ _ _ _ _ _ g
  have r1 := charge_law _ _ _ _ _ _ _ _ g e
  have y1 := (cheaper r1 light.1 (light.2 _ r1.1)).2.1
  exact Nat.le_trans y1 (Nat.min_le_left _ _)

theorem rarest_law : RarestLaw := by
  intro k n w x light
  apply Iff.trans (full_law _ _ _)
  constructor
  · rintro ⟨stock,y,v,r,s⟩
    have a := light.2 y v
    exact ⟨stock,light.1,Nat.lt_of_le_of_lt a r,Nat.le_trans (Nat.add_le_add_right a _) s⟩
  · rintro ⟨stock,h⟩
    exact ⟨stock,x,h⟩

private theorem all_size (n : Nat) : size n AllSlots=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size,ih];rfl

private theorem unpinned (k n w) : Gaps k n w NoLock=k := by
  have v : ∀i,i<k → Skip n w NoLock i=AllSlots i := by
    intro i _
    cases e : Skip n w NoLock i with
    | true => rfl
    | false =>
      obtain ⟨_,_,f,_⟩ := (missing_law _ _ _ _).mp e
      exact Bool.noConfusion (show false=true from f)
  exact Eq.trans (sizes _ _ _ v) (all_size _)

private theorem unshielded {k n w x} (present : Present k n w x) :
    Missing k n w<k := by
  have g : Missing k n w<Gaps k n w (AllowOpen w true x) :=
    (expose_law _ _ _ _).mpr ⟨x,present,open_skip _ _ _ _⟩
  exact Nat.lt_of_lt_of_le g (bounded k _)

theorem exist_law : ExistLaw := by
  intro k n w
  constructor
  · intro missing
    have g : Missing k n w<Gaps k n w NoLock := by rw [unpinned];exact missing
    obtain ⟨y,p,_⟩ := (expose_law _ _ _ _).mp g
    have smallest : ∀j,∃x,Present k n w x ∧
        ∀i,i<j → Present k n w i → Multiplicity n w x≤Multiplicity n w i := by
      intro j;induction j with
      | zero => exact ⟨y,p,fun i l => False.elim (Nat.not_lt_zero _ l)⟩
      | succ j ih =>
        obtain ⟨x,u,r⟩ := ih
        by_cases less : Present k n w j ∧ Multiplicity n w j<Multiplicity n w x
        · refine ⟨j,less.1,?_⟩
          intro i l v
          by_cases eq : i=j
          · subst i;exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_of_lt less.2) (r i (by omega) v)
        · refine ⟨x,u,?_⟩
          intro i l v
          by_cases eq : i=j
          · subst i;exact Nat.le_of_not_lt (fun z => less ⟨v,z⟩)
          · exact r _ (by omega) v
    obtain ⟨x,h,r⟩ := smallest k
    exact ⟨x,h,fun i v => r i v.1 v⟩
  · rintro ⟨x,h,_⟩
    exact unshielded h

theorem interval_law : IntervalLaw := by
  intro k n w x h p light
  apply Iff.trans (rare_law _ _ _ _ _ _ light)
  have pn : Present k n w x := light.1
  have pos : 0<Multiplicity n w x := pn.2
  have b : Bad n w≤n := bounded n _
  cases h <;>
    simp only [Route,Charge,Limit,Ceiling,both,leN,ltN,choose,least,eqB,lit,implies,minus,one,zero,addN,pn] <;>
    simp <;> omega

theorem budget_law : BudgetLaw := by
  intro k n w x h p a light
  apply Iff.trans (within_law _ _ _ _ _ _)
  constructor
  · rintro ⟨i,r,g,t⟩
    obtain ⟨v,s⟩ := (interval_law _ _ _ _ _ _ light).mp r
    have lo : i≤Spend k n w h p := Nat.le_min.mpr ⟨g,s⟩
    exact ⟨Nat.le_trans v lo,Nat.le_trans t (Nat.add_le_add_right lo _)⟩
  · rintro ⟨r,t⟩
    exact ⟨Spend k n w h p,(interval_law _ _ _ _ _ _ light).mpr ⟨r,Nat.min_le_right _ _⟩,
      Nat.min_le_left _ _,t⟩

theorem empty_law : EmptyLaw := by
  intro k n w e h yes
  obtain ⟨x,v⟩ := (reach_law _ _ _ _).mp yes
  have bad := unshielded v.1
  change Missing k n w=k at e;omega

private theorem copy_count {x} (p : Present four five DoubleCopy x) :
    Multiplicity five DoubleCopy x=2 := by
  obtain ⟨i,l,yes⟩ := nonzero.mp p.2
  have eq : DoubleCopy i=x+1 := at_iff.mp yes
  have small : x<4 := p.1
  unfold DoubleCopy below choose two four five zero one at eq
  split at eq <;> first | omega | skip
  split at eq <;> first | omega | skip
  have low : x=0 := by omega
  subst x;rfl

theorem example_law : ExampleLaw := by
  refine ⟨WarningFile.witness_law four five (Nat.le_refl _) (Nat.le_refl _),?_,?_,?_⟩
  · apply (file_law _ _ _).mpr
    unfold Stock both leN ltN;decide +kernel
  · intro h
    obtain ⟨x,p,c⟩ := (two_law _ _ _).mp h
    have bad : Multiplicity five DoubleCopy x+2≤3 := c
    have e := copy_count p;omega
  · intro h
    obtain ⟨x,p,c,_⟩ := (seven_law _ _ _).mp h
    have bad : Multiplicity five DoubleCopy x<2 := c
    have e := copy_count p;omega

end Rarest
