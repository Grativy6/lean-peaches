import DecisionTime

/-! Rechecking records under two budgets. A protected position must keep its original label. -/
namespace SlotRepair
open RunNames LineItems EveryQuote DecisionTime
def below (i n : Nat) := decide (i<n)
def larger (a b : Nat) := max a b

def AllSlots : Mark :=
fun _ => lit

def NoLock : Mark :=
fun _ => off

def Good : View → Mark :=
fun w i => notB (sameN (w i) zero)

def Wrong : View → Mark :=
fun w i => sameN (w i) zero

def Changed : View → View → Mark :=
fun w v i => notB (sameN (w i) (v i))

def Skip : Nat → View → Mark → Mark :=
fun n w l x => notB (anyIndex n (fun i => andB (l i) (sameN (w i) (successor x))))

def Gaps : Nat → Nat → View → Mark → Nat :=
fun k n w l => size k (Skip n w l)

def Missing : Nat → Nat → View → Nat :=
fun k n w => Gaps k n w AllSlots

def Bad : Nat → View → Nat :=
fun n w => size n (Wrong w)

def Free : Nat → Mark → Nat :=
fun n l => minus n (size n l)

def Safe : Nat → View → Mark → Prop :=
fun n w l => EveryQuote.Sub n l (Good w)

def Fixed : Nat → View → Mark → View → Prop :=
fun n w l v => allN (fun i => implies (ltN i n)
   (implies (eqB (l i) lit) (eqN (w i) (v i))))

def Done : Nat → Nat → View → Prop :=
fun k n v => both (Safe n v AllSlots) (allN (fun x => implies (ltN x k)
    (someN (fun i => both (ltN i n) (eqN (v i) (successor x))))))

def Extension : Nat → Nat → View → Mark → Nat → View → Prop :=
fun k n w l a v => both (Fixed n w l v) (Done k (addN n a) v)

def Allows : Nat → Nat → View → Mark → Nat → Nat → Prop :=
fun k n w l p a => someN (fun q => both (leN q a) (someMap (fun v =>
   both (Extension k n w l q v) (leN (size n (Changed w v)) p))))

def Checks : Nat → Nat → View → Mark → Nat → Nat → Prop :=
fun k n w l p a => both (Safe n w l)
   (both (leN (Gaps k n w l) (addN (Free n l) a))
    (both (leN (Bad n w) p) (leN (Missing k n w) (addN p a))))

def MinAdd : Nat → Nat → View → Mark → Nat :=
fun k n w l => minus (Gaps k n w l) (Free n l)

def MinTouch : Nat → Nat → View → Nat :=
fun k n w => larger (Bad n w) (Missing k n w)

def MinOld : Nat → Nat → View → Nat → Nat :=
fun k n w a => larger (Bad n w) (minus (Missing k n w) a)

def WholePrice : Nat → Nat → View → Mark → Nat → Prop :=
fun k n w l c => someN (fun p => someN (fun a =>
   both (leN (addN p a) c) (Allows k n w l p a)))

def Supply : Nat → Mark → Nat → Mark → View → Prop :=
fun k s n t v => allN (fun x => implies (ltN x k) (implies (eqB (s x) lit)
   (someN (fun i => both (ltN i n) (both (eqB (t i) lit) (eqN (v i) (successor x)))))))

def Anchor : Nat → Nat → View → Mark → Mark → Prop :=
fun k n w l t => both (EveryQuote.Sub n l t) (both (Safe n w t)
   (both (eqN (Gaps k n w t) (Missing k n w))
     (leN (addN (size n t) (Missing k n w)) (addN (size n l) (Gaps k n w l)))))

def Best : Nat → Nat → View → Mark → Nat → Nat → Prop :=
fun k n w l p a => both (Allows k n w l p a) (allN (fun i => allN (fun j =>
   implies (leN i p) (implies (leN j a) (implies (Allows k n w l i j)
    (both (eqN p i) (eqN a j)))))))

def Trio : View :=
fun i => choose (sameN i two) zero one

def BothCopies : Mark :=
fun i => below i two

def Blocked : Nat → View → Mark → Bool :=
fun n w l => anyIndex n (fun i => andB (l i) (Wrong w i))

def Score : Nat → Nat → View → Mark → Nat → Nat → Nat :=
fun k n w l p a => addN (choose (Blocked n w l) one zero)
    (addN (choose (below (addN (Free n l) a) (Gaps k n w l)) two zero)
      (addN (choose (below p (Bad n w)) four zero)
        (choose (below (addN p a) (Missing k n w)) (power three) zero)))

def FourRows : View :=
fun i => choose (below i two) one (choose (sameN i two) two zero)

def LastOnly : Mark :=
fun i => sameN i three

def Pack : Bool → Bool → Bool → Bool → Nat :=
fun h i j y => addN (choose h one zero) (addN (choose i two zero)
   (addN (choose j four zero) (choose y (power three) zero)))

def MissingLaw : Prop :=
allN (fun n => allMap (fun w => eachMark (fun l => allN (fun x =>
  iffP (eqB (Skip n w l x) off)
    (someN (fun i => both (ltN i n) (both (eqB (l i) lit) (eqN (w i) (successor x)))))))))

def SupplyLaw : Prop :=
allN (fun k => eachMark (fun s => allN (fun n => eachMark (fun t =>
  iffP (someMap (fun v => Supply k s n t v)) (leN (size k s) (size n t))))))

def GuardLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun a =>
  iffP (someMap (fun v => Extension k n w l a v))
   (both (Safe n w l) (leN (Gaps k n w l) (addN (Free n l) a))))))))

def PreserveLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  implies (Safe n w l) (someRead (fun t => Anchor k n w l t))))))

def RoomLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  implies (Safe n w l)
    (leN (addN (Gaps k n w l) (Bad n w)) (addN (Free n l) (Missing k n w)))))))

def NecessaryLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  implies (Allows k n w l p a) (Checks k n w l p a)))))))

def SufficientLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  implies (Checks k n w l p a)
    (someMap (fun v => both (Extension k n w l a v) (leN (size n (Changed w v)) p)))))))))

def BudgetLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a) (Checks k n w l p a)))))))

def FrontierLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a) (both (Safe n w l)
    (both (leN (Bad n w) p) (both (leN (MinAdd k n w l) a)
       (leN (MinTouch k n w) (addN p a)))))))))))

def VetoLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  iffP (someN (fun p => someN (fun a => Allows k n w l p a))) (Safe n w l)))))

def OldLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a)
    (both (Safe n w l) (both (leN (MinAdd k n w l) a) (leN (MinOld k n w a) p)))))))))

def NewLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a) (both (Safe n w l) (both (leN (Bad n w) p)
    (leN (larger (MinAdd k n w l) (minus (Missing k n w) p)) a)))))))))

def TotalLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun c =>
  iffP (WholePrice k n w l c) (both (Safe n w l) (leN (MinTouch k n w) c)))))))

def SegmentLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Best k n w l p a) (both (Safe n w l)
   (both (leN (Bad n w) p) (both (leN (MinAdd k n w l) a)
    (eqN (addN p a) (MinTouch k n w)))))))))))

def SameCostLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun c =>
  implies (Safe n w l)
    (iffP (WholePrice k n w l c) (WholePrice k n w NoLock c)))))))

def AppendLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun a =>
  iffP (Allows k n w l zero a) (both (eqN (Bad n w) zero) (leN (Missing k n w) a)))))))

def ExampleLaw : Prop :=
both (Allows three three Trio NoLock two zero)
   (both (deny (Allows three three Trio BothCopies two zero))
    (both (Allows three three Trio BothCopies one one)
       (allN (fun p => allN (fun a => deny (Allows three three Trio AllSlots p a))))))

def BlockLaw : Prop :=
allN (fun n => allMap (fun w => eachMark (fun l =>
  iffP (eqB (Blocked n w l) off) (Safe n w l))))

def ScoreLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (eqN (Score k n w l p a) zero) (Allows k n w l p a)))))))

def IndependenceLaw : Prop :=
both (eqN (Score four four FourRows LastOnly one one) one)
   (both (eqN (Score four four FourRows BothCopies two zero) two)
    (both (eqN (Score four four FourRows NoLock zero two) four)
      (eqN (Score four four FourRows NoLock one zero) (power three))))

def ChoicesLaw : Prop :=
both (Best four four FourRows NoLock two zero)
   (both (Best four four FourRows NoLock one one)
    (both (Best four four FourRows BothCopies one one)
      (deny (Allows four four FourRows BothCopies two zero))))

def DecodeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a => allB (fun h => allB (fun d => allB (fun f => allB (fun g =>
  iffP (eqN (Score k n w l p a) (Pack h d f g))
   (both (eqB (Blocked n w l) h)
     (both (eqB (below (addN (Free n l) a) (Gaps k n w l)) d)
       (both (eqB (below p (Bad n w)) f) (eqB (below (addN p a) (Missing k n w)) g))))))))))))))

def RangeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  ltN (Score k n w l p a) (power four)))))))

def AbsentLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  neN (Score k n w l p a) six))))))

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

theorem missing_law : MissingLaw := by
  intro n w l x
  unfold Skip notB andB sameN eqB eqN lit off someN both ltN iffP
  simp only [Bool.not_eq_false',any_ok,Bool.and_eq_true,decide_eq_true_eq]

private theorem select_many (n : Nat) (p : Nat → Nat → Prop)
    (yes : ∀i,i<n → ∃j,p i j) : ∃f : View,∀i,i<n → p i (f i) := by
  let f := fun i => if l : i<n then Classical.choose (yes i l) else 0
  refine ⟨f,?_⟩
  intro i l;unfold f;rw [dite_eq_left l];exact Classical.choose_spec (yes i l)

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

private theorem rank_unique {s : Mark} {i j : Nat} (a : s i=true) (b : s j=true)
    (e : size i s=size j s) : i=j := by
  by_cases h : i<j
  · have v := rank_lt h a;omega
  by_cases g : j<i
  · have v := rank_lt g b;omega
  omega

private theorem read_rank (n : Nat) (s : Mark) (z : Nat) (l : z<size n s) :
    ∃i,i<n ∧ s i=true ∧ size i s=z := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    rw [size] at l
    by_cases e : z<size n s
    · obtain ⟨i,g,a,b⟩ := ih e
      exact ⟨i,by omega,a,b⟩
    · cases h : s n with
      | true => rw [h] at l;exact ⟨n,by omega,h,by simp only [ite_true] at l;omega⟩
      | false => simp [h] at l;omega

private theorem decode (n : Nat) (s : Mark) :
    ∃ f : View,∀ z,z<size n s → f z<n ∧ s (f z)=true ∧ size (f z) s=z :=
  select_many _ (fun z i => i<n ∧ s i=true ∧ size i s=z) (read_rank n s)

theorem supply_law : SupplyLaw := by
  intro k s n t
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨f,good⟩ := decode k s
    have hit : ∀z,z<size k s → ∃i,i<n ∧ t i=true ∧ v i=f z+1 :=
      fun z l => h _ (good z l).1 (good z l).2.1
    obtain ⟨w,loc⟩ := select_many _ _ hit
    apply (RunNames.capacity_law _ _).mp
    refine ⟨fun z => size (w z) t,fun z l => rank_lt (loc z l).1 (loc z l).2.1,
      (label_law _ _).mpr ?_⟩
    intro x y a b e
    have equal := rank_unique (loc x a).2.1 (loc y b).2.1 e
    have p := (loc x a).2.2
    rw [equal,(loc y b).2.2] at p
    have val : f y=f x := by omega
    exact Eq.trans (good x a).2.2.symm (Eq.trans (congrArg (fun j => size j s) val.symm) (good y b).2.2)
  · intro total
    obtain ⟨f,good⟩ := decode k s
    obtain ⟨w,loc⟩ := decode n t
    refine ⟨fun i => f (size i t)+1,?_⟩
    intro x l yes
    have g := rank_lt l yes
    obtain ⟨a,b,c⟩ := loc _ (Nat.lt_of_lt_of_le g total)
    refine ⟨_,a,b,?_⟩
    change f (size (w (size x s)) t)+1=x+1
    rw [c,rank_unique (good _ g).2.1 yes (good _ g).2.2]

private def unlocked (n : Nat) (l : Mark) (i : Nat) := !((decide (i<n)) && l i)

private theorem room (n : Nat) (l : Mark) (a : Nat) :
    size (n+a) (unlocked n l)=Free n l+a := by
  have counts : ∀j,j≤n → size j (unlocked n l)+size j l=j := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro e
      have p := ih (by omega)
      have z : unlocked n l j=(!l j) := by simp [unlocked,show j<n from e]
      cases f : l j <;> simp only [size,z,f] <;> simp <;> omega
  induction a with
  | zero => have p := counts n (Nat.le_refl _);simp only [Free,minus,Nat.add_zero];omega
  | succ a ih =>
    have z : unlocked n l (n+a)=true := by simp [unlocked]
    change size ((n+a)+1) _ = _
    rw [size,z,ih];rfl

private theorem right {v : View} {i} : Good v i=true ↔ v i≠0 := by
  by_cases e : v i=0 <;> simp [Good,notB,sameN,zero,e]

private theorem outside {n l i} : unlocked n l i=false ↔ i<n ∧ l i=true := by
  simp [unlocked]

theorem guard_law : GuardLaw := by
  intro k n w l a
  have capacity : (∃v,Supply k (Skip n w l) (n+a) (unlocked n l) v) ↔
      Gaps k n w l≤Free n l+a := by
    rw [← room]
    exact supply_law _ _ _ _
  constructor
  · rintro ⟨v,fix,valid,seen⟩
    constructor
    · intro i g on
      apply right.mpr
      have e : w i=v i := fix i g on
      have z : i<n := g
      rw [e];exact right.mp (valid i (by change i<n+a;omega) rfl)
    · apply capacity.mp
      refine ⟨v,?_⟩
      intro x g missing
      obtain ⟨i,t,yes⟩ := seen x g
      refine ⟨i,t,?_,yes⟩
      change unlocked n l i=true
      cases e : unlocked n l i with
      | true => rfl
      | false =>
        obtain ⟨r,z⟩ := outside.mp e
        have b : Skip n w l x=false :=
          (missing_law _ _ _ _).mpr ⟨i,r,z,Eq.trans (fix i r z) yes⟩
        exact Bool.noConfusion (Eq.trans b.symm missing : false=true)
  · rintro ⟨safe,h⟩
    obtain ⟨supply,ok⟩ := capacity.mpr h
    let v := fun i => if unlocked n l i then (if supply i=0 then k+1 else supply i) else w i
    have fixed : Fixed n w l v := by
      intro i g y
      change w i=v i
      simp [v,outside.mpr (show i<n ∧ l i=true from ⟨g,y⟩)]
    refine ⟨v,fixed,?_,?_⟩
    · intro i _ _
      apply right.mpr
      cases b : unlocked n l i with
      | true =>
        simp only [v,b,ite_true]
        split <;> omega
      | false =>
        obtain ⟨r,z⟩ := outside.mp b
        have neq : w i≠0 := right.mp (safe _ r z)
        simpa [v,b] using neq
    · intro x g
      cases b : Skip n w l x with
      | false =>
        obtain ⟨i,e,z,yes⟩ := (missing_law _ _ _ _).mp b
        have r : i<n := e
        exact ⟨i,by change i<n+a;omega,Eq.trans (Eq.symm (fixed _ e z)) yes⟩
      | true =>
        obtain ⟨i,e,z,yes⟩ := ok x g b
        change unlocked n l i=true at z
        change supply i=x+1 at yes
        exact ⟨i,e,by change v i=x+1;simp [v,z,yes]⟩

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

private theorem rem_size {k n w s t} (g : EveryQuote.Sub n s t) :
    Gaps k n w t≤Gaps k n w s := subset_size (fun x _ e => skip_mono g x e)

private def includeAt (s : Mark) (i j : Nat) := s j || decide (j=i)

private theorem size_add (n : Nat) (s : Mark) (i : Nat) : size n (includeAt s i)≤size n s+1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases e : i=n
    · have same : size n (includeAt s i)=size n s := by
        apply sizes
        intro j l
        simp [includeAt,show j≠i by omega]
      rw [size,size,same];split <;> split <;> omega
    · have same : includeAt s i n=s n := by simp [includeAt,Ne.symm e]
      rw [size,size,same];omega

private theorem sandwich {k n w s t} (sub : EveryQuote.Sub n s t)
    (all : Gaps k n w s=Missing k n w) : Gaps k n w t=Missing k n w := by
  have g : Gaps k n w t≤Gaps k n w s := rem_size sub
  have h : Gaps k n w AllSlots≤Gaps k n w t := rem_size (fun _ _ _ => rfl)
  exact Nat.le_antisymm (Nat.le_trans g (Nat.le_of_eq all)) h

theorem preserve_law : PreserveLaw := by
  intro k n w l valid
  induction k with
  | zero => exact ⟨l,fun _ _ x => x,valid,rfl,Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨t,sub,safe,same,price⟩ := ih
    change Gaps k n w t=Missing k n w at same
    change size n t+Missing k n w≤size n l+Gaps k n w l at price
    have step : ∀s,Gaps (k+1) n w s=Gaps k n w s+(if Skip n w s k then 1 else 0) :=
      fun _ => rfl
    have real : Missing (k+1) n w=Missing k n w+(if Skip n w AllSlots k then 1 else 0) := rfl
    by_cases h : Skip n w t k=Skip n w AllSlots k
    · refine ⟨t,sub,safe,?_,?_⟩
      · unfold eqN;rw [step,real,same,h]
      · unfold leN addN;rw [real,step]
        cases e : Skip n w AllSlots k with
        | false => simp;split <;> omega
        | true =>
          have u := skip_mono (s:=l) (fun _ _ _ => rfl) k e
          simp [u];omega
    · have seen : Skip n w AllSlots k=false := by
        cases b : Skip n w AllSlots k with
        | false => rfl
        | true => exact False.elim (h ((skip_mono (s:=t) (fun _ _ _ => rfl) k b).trans b.symm))
      have miss : Skip n w t k=true := by rw [seen] at h;cases c : Skip n w t k <;> simp_all
      have need := skip_mono sub k miss
      obtain ⟨i,e,_,yes⟩ := (missing_law _ _ _ _).mp seen
      have more : EveryQuote.Sub n t (includeAt t i) := fun _ _ v => (Bool.or_eq_true _ _).mpr (Or.inl v)
      have on : includeAt t i i=true := by simp [includeAt]
      have filled : Skip n w (includeAt t i) k=false := (missing_law _ _ _ _).mpr ⟨i,e,on,yes⟩
      refine ⟨includeAt t i,fun x g y => more x g (sub x g y),?_,?_,?_⟩
      · intro x g y
        rcases (Bool.or_eq_true _ _).mp y with z|z
        · exact safe _ g z
        · have eq : x=i := of_decide_eq_true z
          subst x;apply right.mpr;change w i=k+1 at yes;omega
      · unfold eqN;rw [step,real,sandwich more same,filled,seen]
      · have r := size_add n t i
        unfold leN addN;rw [real,step,seen,need];simp;omega

private theorem diff {n s t} (g : EveryQuote.Sub n t s) :
    size n (fun i => s i && !t i) + size n t = size n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have first := ih (fun i l => g i (Nat.lt_succ_of_lt l))
    have last : t n=true → s n=true := g n (Nat.lt_succ_self _)
    cases a : s n <;> cases b : t n <;> simp [size,a,b] at last ⊢ <;> omega

private theorem good_total (n w) : size n (Good w)+Bad n w=n := by
  unfold Bad
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Good w n=(!Wrong w n) := rfl
    cases b : Wrong w n <;> simp [size,h,b] <;> omega

theorem room_law : RoomLaw := by
  intro k n w l valid
  let old := Skip n w l
  let missing := Skip n w AllSlots
  let good := Good w
  have cover : Supply k (fun x => old x && !missing x) n (fun i => good i && !l i) w := by
    intro x g h
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
    have miss : Skip n w AllSlots x=false := by simpa [missing] using b
    obtain ⟨i,v,_,y⟩ := (missing_law _ _ _ _).mp miss
    have z : l i=false := by
      cases e : l i with
      | false => rfl
      | true =>
        have no : Skip n w l x=false := (missing_law _ _ _ _).mpr ⟨i,v,e,y⟩
        exact Bool.noConfusion ((Eq.symm no).trans a : false=true)
    have t : good i=true := right.mpr (by change w i=x+1 at y;omega)
    exact ⟨i,v,show (good i && !l i)=true by simp [t,z],y⟩
  have f := (supply_law _ _ _ _).mp ⟨w,cover⟩
  have sub : EveryQuote.Sub k missing old :=
    fun x _ u => skip_mono (fun _ _ _ => rfl) x u
  have g := diff sub
  have h := diff (show EveryQuote.Sub n l good from valid)
  have total : size n good+Bad n w=n := good_total _ _
  change size k old+Bad n w ≤ n-size n l+size k missing
  unfold leN at f
  omega

private theorem unchanged {n w v} :
    size n (fun i => sameN (w i) (v i))+size n (Changed w v)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : Changed w v n=(!sameN (w n) (v n)) := rfl
    cases b : sameN (w n) (v n) <;> simp [size,e,b] <;> omega

theorem necessary_law : NecessaryLaw := by
  rintro k n w l p a ⟨q,cap,v,ext,spent⟩
  have s := (guard_law _ _ _ _ _).mp ⟨v,ext⟩
  let kept := fun i => sameN (w i) (v i)
  have ext2 : Extension k n w kept q v :=
    ⟨fun i _ h => show w i=v i from of_decide_eq_true h,ext.2⟩
  obtain ⟨safe,low⟩ := (guard_law _ _ _ _ _).mp ⟨v,ext2⟩
  have g : size n kept≤size n (Good w) := subset_size safe
  have v1 : Missing k n w≤Gaps k n w kept := rem_size (fun _ _ _ => rfl)
  have v2 : size n kept+size n (Changed w v)=n := unchanged
  have v3 := good_total n w
  have req := s.2
  unfold leN addN Free minus at req low
  unfold leN at spent cap
  unfold Checks leN addN Free minus
  exact ⟨s.1,by omega,by omega,by omega⟩

private def initial (s : Mark) (c i : Nat) := s i && decide (size i s<c)

private theorem initial_count (s : Mark) (c n : Nat) : size n (initial s c) = min c (size n s) := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    simp only [size,ih]
    cases h : s n <;> by_cases p : size n s<c <;> simp [initial,h,p] <;> omega

private theorem grow {n : Nat} {s t : Mark} (sub : EveryQuote.Sub n s t)
    (c : Nat) (a : size n s ≤ c) (b : c≤size n t) :
    ∃u,EveryQuote.Sub n s u ∧ EveryQuote.Sub n u t ∧ size n u=c := by
  let r := fun i => t i && !s i
  let v := initial r (c-size n s)
  let u := fun i => s i || v i
  have yes : EveryQuote.Sub n s u := fun _ _ p => (Bool.or_eq_true _ _).mpr (Or.inl p)
  have prop (i : Nat) (p : v i=true) : t i=true ∧ s i=false := by
    have g : r i=true := ((Bool.and_eq_true _ _).mp p).1
    simpa [r] using g
  refine ⟨u,yes,?_,?_⟩
  · intro i l p
    rcases (Bool.or_eq_true _ _).mp p with x|x
    · exact sub _ l x
    · exact (prop i x).1
  · have remain : size n r+size n s = size n t := diff sub
    have count : size n v=min (c-size n s) (size n r) := initial_count _ _ _
    have e : size n (fun i => u i && !s i)=size n v := by
      apply sizes
      intro i _
      cases p : v i with
      | false => simp [u,p]
      | true => simp [u,p,(prop i p).2]
    have all := diff yes
    omega

theorem sufficient_law : SufficientLaw := by
  rintro k n w l p a ⟨valid,space,conflict,absent⟩
  obtain ⟨t,more,safe,same,cost⟩ := preserve_law _ _ _ _ valid
  have total := good_total n w
  have sub := subset_size safe
  have lim := bounded n l
  simp only [leN,Free,minus,addN] at space conflict absent cost
  let c := max (size n t) (n-p)
  obtain ⟨u,fromT,good,value⟩ := grow safe c (by unfold c;omega) (by unfold c;omega)
  have enough : Gaps k n w u ≤ Free n u + a := by
    rw [sandwich fromT same]
    unfold Free minus
    unfold c at value;omega
  obtain ⟨v,f,done⟩ := (guard_law _ _ _ _ _).mpr ⟨good,enough⟩
  have fixed : Fixed n w l v := fun i g y => f _ g (fromT _ g (more _ g y))
  have stable : EveryQuote.Sub n u (fun i => sameN (w i) (v i)) := by
    intro i l y
    have z : w i=v i := f i l y
    exact decide_eq_true z
  have x := subset_size stable
  have y := unchanged (n:=n) (w:=w) (v:=v)
  exact ⟨v,⟨fixed,done⟩,by unfold leN;unfold c at value;omega⟩

theorem budget_law : BudgetLaw := by
  intro k n w l p a
  refine ⟨necessary_law _ _ _ _ _ _,?_⟩
  intro ok
  exact ⟨a,Nat.le_refl _,sufficient_law k n w l p a ok⟩

theorem frontier_law : FrontierLaw := by
  intro k n w l p a
  apply Iff.trans (budget_law _ _ _ _ _ _)
  unfold Checks both leN MinAdd MinTouch minus larger addN
  exact and_congr_right (fun _ => by omega)

theorem veto_law : VetoLaw := by
  intro k n w l
  constructor
  · rintro ⟨p,a,r⟩
    exact (necessary_law _ _ _ _ _ _ r).1
  · intro safe
    refine ⟨MinTouch k n w,MinAdd k n w l,(frontier_law _ _ _ _ _ _).mpr ⟨safe,?_,Nat.le_refl _,?_⟩⟩
    · exact Nat.le_max_left _ _
    · exact Nat.le_add_right _ _

theorem old_law : OldLaw := by
  intro k n w l p a
  apply Iff.trans (budget_law _ _ _ _ _ _)
  unfold Checks both leN MinAdd MinOld minus larger addN
  exact and_congr_right (fun _ => by omega)

theorem new_law : NewLaw := by
  intro k n w l p a
  apply Iff.trans (budget_law _ _ _ _ _ _)
  unfold Checks both leN MinAdd minus larger addN
  exact and_congr_right (fun _ => by omega)

private theorem fits_floor {k n w l} (safe : Safe n w l) :
    Bad n w+MinAdd k n w l ≤ MinTouch k n w := by
  have s := room_law k n w l safe
  unfold leN addN at s
  unfold MinAdd MinTouch minus larger
  omega

theorem total_law : TotalLaw := by
  intro k n w l c
  constructor
  · rintro ⟨p,a,e,r⟩
    obtain ⟨safe,_,_,enough⟩ := (frontier_law _ _ _ _ _ _).mp r
    exact ⟨safe,Nat.le_trans enough e⟩
  · rintro ⟨safe,e⟩
    let p := Bad n w
    let a := MinTouch k n w-p
    have b := fits_floor (k:=k) safe
    have add : p+a=MinTouch k n w := by unfold a p;omega
    have space : MinAdd k n w l ≤ a := by unfold a p;omega
    exact ⟨p,a,Nat.le_trans (Nat.le_of_eq add) e,
      (frontier_law _ _ _ _ _ _).mpr ⟨safe,Nat.le_refl _,space,Nat.le_of_eq add.symm⟩⟩

theorem segment_law : SegmentLaw := by
  intro k n w l p a
  constructor
  · rintro ⟨ok,low⟩
    obtain ⟨safe,old,more,enough⟩ := (frontier_law _ _ _ _ _ _).mp ok
    refine ⟨safe,old,more,?_⟩
    have base := fits_floor (k:=k) safe
    simp only [leN,addN] at old more enough
    change p+a=MinTouch k n w
    by_cases smaller : p+a≤MinTouch k n w
    · omega
    by_cases h : Bad n w<p
    · have yes : Allows k n w l (p-1) a :=
        (frontier_law _ _ _ _ _ _).mpr ⟨safe,by unfold leN;omega,more,by unfold leN addN;omega⟩
      have e : p=p-1 := (low _ _ (Nat.sub_le _ _) (Nat.le_refl _) yes).1
      omega
    · have yes : Allows k n w l p (a-1) :=
        (frontier_law _ _ _ _ _ _).mpr ⟨safe,old,by unfold leN;omega,by unfold leN addN;omega⟩
      have e : a=a-1 := (low _ _ (Nat.le_refl _) (Nat.sub_le _ _) yes).2
      omega
  · rintro ⟨safe,old,more,same⟩
    refine ⟨(frontier_law _ _ _ _ _ _).mpr ⟨safe,old,more,Nat.le_of_eq (Eq.symm same)⟩,?_⟩
    intro i j l g ok
    have hi := ((frontier_law _ _ _ _ _ _).mp ok).2.2.2
    unfold leN addN at hi;unfold eqN addN at same;unfold leN at l g
    unfold both eqN;omega

private theorem no_lock (n w) : Safe n w NoLock :=
  fun _ _ z => Bool.noConfusion (show false=true from z)

theorem same_cost_law : SameCostLaw := by
  intro k n w l c safe
  exact Iff.trans (total_law _ _ _ _ _) ((Iff.trans (and_iff_right safe)
    (and_iff_right (no_lock n w)).symm).trans (total_law _ _ _ _ _).symm)

private theorem no_cost {n w} (b : Bad n w=0) (l : Mark) : Safe n w l := by
  intro i g _
  cases h : Good w i with
  | true => rfl
  | false =>
    have y : Wrong w i=true := by
      change (!Wrong w i)=false at h
      simpa using h
    have s : size i (Wrong w)<Bad n w := rank_lt g y
    omega

theorem append_law : AppendLaw := by
  intro k n w l a
  apply Iff.trans (budget_law _ _ _ _ _ _)
  unfold Checks both eqN leN zero addN
  constructor
  · rintro ⟨_,_,_,_⟩;omega
  · rintro ⟨e,g⟩
    have p := no_cost e l
    have hi := room_law k n w l p
    unfold leN addN at hi
    exact ⟨p,by omega,by omega,by omega⟩

theorem example_law : ExampleLaw := by
  have safe : Safe three Trio BothCopies := by
    intro i l x
    change i<3 at l
    change below i two=true at x
    have u : i<2 := of_decide_eq_true x
    apply right.mpr
    simp [Trio,sameN,choose,one,two,show i≠2 by omega]
  have no : ¬Safe three Trio AllSlots := by
    intro h
    have bad : false=true := h 2 (by change 2<3;decide) rfl
    contradiction
  refine ⟨(budget_law _ _ _ _ _ _).mpr ⟨no_lock _ _,?_,?_,?_⟩,?_,
    (budget_law _ _ _ _ _ _).mpr ⟨safe,?_,?_,?_⟩,?_⟩
  all_goals first | unfold leN;decide +kernel | skip
  · intro yes
    have v : 2≤1 := (necessary_law _ _ _ _ _ _ yes).2.1
    omega
  · exact fun _ _ yes => no (necessary_law _ _ _ _ _ _ yes).1

theorem block_law : BlockLaw := by
  intro n w l
  constructor
  · intro h i g y
    cases z : Wrong w i with
    | false =>
      change (!Wrong w i)=true
      simp [z]
    | true =>
      have yes : Blocked n w l=true :=
        (any_ok _ _).mpr ⟨i,g,(Bool.and_eq_true _ _).mpr ⟨y,z⟩⟩
      exact Bool.noConfusion (yes.symm.trans h : true=false)
  · intro safe
    change Blocked n w l=false
    cases eq : Blocked n w l with
    | false => rfl
    | true =>
      obtain ⟨i,r,g⟩ := (any_ok _ _).mp eq
      obtain ⟨on,z⟩ := (Bool.and_eq_true _ _).mp g
      have bad : (!Wrong w i)=true := safe i r on
      simp [z] at bad

theorem score_law : ScoreLaw := by
  intro k n w l p a
  apply Iff.trans _ (budget_law _ _ _ _ _ _).symm
  have block : Blocked n w l=false ↔ Safe n w l := block_law _ _ _
  unfold Score Checks both leN eqN choose below addN zero one two three four power
  rw [← block]
  cases Blocked n w l <;> simp <;> omega

theorem independence_law : IndependenceLaw := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem choices_law : ChoicesLaw := by
  have safe : Safe four FourRows BothCopies := (block_law _ _ _).mp rfl
  refine ⟨(segment_law _ _ _ _ _ _).mpr ⟨no_lock _ _,?_,?_,rfl⟩,
    (segment_law _ _ _ _ _ _).mpr ⟨no_lock _ _,?_,?_,rfl⟩,
    (segment_law _ _ _ _ _ _).mpr ⟨safe,?_,?_,rfl⟩,?_⟩
  all_goals first | unfold leN;decide +kernel | skip
  · intro yes
    have bad : 2=0 := (score_law _ _ _ _ _ _).mpr yes
    contradiction

private theorem unpack (b c d e f g h i : Bool) :
    Pack b c d e=Pack f g h i ↔ b=f ∧ c=g ∧ d=h ∧ e=i := by
  revert b c d e f g h i
  decide +kernel

theorem decode_law : DecodeLaw := by
  intro k n w l p a h d f g
  exact unpack _ _ _ _ _ _ _ _

private theorem four_bits (b c d e : Bool) : Pack b c d e<16 := by
  revert b c d e
  decide +kernel

theorem range_law : RangeLaw := by
  intro k n w l p a
  exact four_bits _ _ _ _

theorem absent_law : AbsentLaw := by
  intro k n w l p a bad
  obtain ⟨h,x,y,z⟩ := (decode_law k n w l p a off lit lit off).mp bad
  have safe := (block_law n w l).mp h
  have roomBound := room_law k n w l safe
  have space : Free n l + a < Gaps k n w l := of_decide_eq_true x
  have short : p < Bad n w := of_decide_eq_true y
  have enough : ¬p+a<Missing k n w := of_decide_eq_false z
  unfold leN addN at roomBound
  omega

end SlotRepair
