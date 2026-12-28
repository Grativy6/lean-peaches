import SlotRepair

/-! How small can a single test file be while exposing every reachable warning? -/
namespace WarningFile
open RunNames LineItems EveryQuote DecisionTime SlotRepair

def Seven : Nat :=
addN six one

def Nine : Nat :=
addN Seven two

def Budgeted : Nat → Nat → Mark → Bool → Nat → Nat → Prop :=
fun k n l mode p a => both (leN p n) (both (leN a k)
   (implies (eqB mode lit) (leN p (Free n l))))

def Run : Nat → Nat → View → Bool → Nat → Mark → Nat → Nat → Prop :=
fun k n w mode z l p a => both (Budgeted k n l mode p a)
   (eqN (Score k n w l p a) z)

def Reach : Nat → Nat → View → Bool → Nat → Prop :=
fun k n w mode z => someRead (fun l => someN (fun p => someN (fun a =>
    Run k n w mode z l p a)))

def Wanted : Nat → Prop :=
fun z => both (ltN z (power four)) (neN z six)

def EveryCode : Nat → Nat → View → Bool → Prop :=
fun k n w mode => allN (fun z => iffP (Reach k n w mode z) (Wanted z))

def Probes : Nat → Nat → View → Bool → Prop :=
fun k n w mode => both (Reach k n w mode two)
  (both (Reach k n w mode Seven) (Reach k n w mode Nine))

def Stock : Nat → Nat → View → Prop :=
fun k n w => both (leN two (Bad n w))
   (both (ltN (Bad n w) (Missing k n w))
    (leN (addN (addN k (Bad n w)) two) (addN n (Missing k n w))))

def Works : Nat → Nat → Bool → Prop :=
fun k n mode => someMap (fun w => EveryCode k n w mode)

def Pin : Nat → Mark :=
fun i j => sameN i j

def Tighten : Mark → Nat → Mark :=
fun l i j => orB (l j) (sameN i j)

def Blanks : Nat → View :=
fun k i => choose (below i two) zero (successor k)

def OneWitness : Nat → View :=
fun k i => choose (sameN i two) one (Blanks k i)

def After : Nat → Mark :=
fun b i => notB (below i b)

def ExceptThird : Mark :=
fun i => notB (sameN i two)

def OnlyLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode => allN (fun z =>
  implies (Reach k n w mode z) (Wanted z))))))

def ForgetLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun z =>
  implies (Reach k n w lit z) (Reach k n w off z)))))

def GapLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  leN (Gaps k n w l) (addN (Free n l) (Missing k n w))))))

def WasteLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  implies (eqB (Blocked n w l) lit)
    (leN (addN (addN k (Free n l)) one) (addN n (Gaps k n w l)))))))

def SevenLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  implies (Reach k n w mode Seven) (leN two (Bad n w))))))

def NineLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  implies (Reach k n w mode Nine)
    (both (ltN (Bad n w) (Missing k n w))
     (leN (addN (addN k (Bad n w)) two) (addN n (Missing k n w))))))))

def TwoLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  implies (Reach k n w lit two) (ltN (Missing k n w) k))))

def SingleLaw : Prop :=
allN (fun n => allMap (fun w => allN (fun i =>
  implies (ltN i n) (implies (eqN (w i) zero) (eqB (Blocked n w (Pin i)) lit)))))

def TightenLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun i =>
  implies (ltN i n) (implies (eqN (w i) zero) (implies (eqB (Blocked n w l) off)
    (both (eqB (Blocked n w (Tighten l i)) lit)
       (both (eqN (Free n l) (successor (Free n (Tighten l i))))
             (eqN (Gaps k n w l) (Gaps k n w (Tighten l i))))))))))))

def ThirdLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  implies (both (Reach k n w mode two) (Reach k n w mode Seven)) (Reach k n w mode three)))))

def GateLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun mode =>
  iffP (EveryCode k n w mode) (Probes k n w mode)))))

def FileLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (EveryCode k n w off) (Stock k n w))))

def PairLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (EveryCode k n w off)
    (both (Reach k n w off Seven) (Reach k n w off Nine)))))

def BlankLaw : Prop :=
allN (fun k => allN (fun n =>
  implies (leN three k) (implies (leN four n) (EveryCode k n (Blanks k) off))))

def SimpleLaw : Prop :=
allN (fun k => allN (fun n =>
  iffP (Works k n off) (both (leN three k) (leN four n))))

def WitnessLaw : Prop :=
allN (fun k => allN (fun n =>
  implies (leN four k) (implies (leN five n) (EveryCode k n (OneWitness k) lit))))

def UsableLaw : Prop :=
allN (fun k => allN (fun n =>
  iffP (Works k n lit) (both (leN four k) (leN five n))))

def ControlLaw : Prop :=
both (EveryCode three four (Blanks three) off) (deny (EveryCode three four (Blanks three) lit))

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

theorem only_law : OnlyLaw := by
  rintro k n w mode z ⟨l,p,a,_,e⟩
  change Score k n w l p a=z at e;subst z
  exact ⟨SlotRepair.range_law _ _ _ _ _ _,absent_law _ _ _ _ _ _⟩

theorem forget_law : ForgetLaw := by
  rintro k n w z ⟨l,p,a,⟨f,g,_⟩,e⟩
  exact ⟨l,p,a,⟨f,g,fun h => Bool.noConfusion (show false=true from h)⟩,e⟩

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

private theorem complement (n s) : size n (fun i => !s i) + size n s=n := by
  induction n with
  | zero => rfl
  | succ n ih => cases y : s n <;> simp [size,y] <;> omega

theorem gap_law : GapLaw := by
  intro k n w l
  let old := Skip n w l
  let missing := Skip n w AllSlots
  have cover : Supply k (fun x => old x && !missing x) n (fun i => !l i) w := by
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
    exact ⟨i,v,show (!l i)=true by simp [z],y⟩
  have f := (supply_law _ _ _ _).mp ⟨w,cover⟩
  have sub : EveryQuote.Sub k missing old :=
    fun x _ u => skip_mono (fun _ _ _ => rfl) x u
  have g := diff sub
  have h := complement n l
  change size k old ≤ n-size n l+size k missing
  unfold leN at f
  omega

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

private theorem bad_index {n w l} (b : Blocked n w l=true) :
    ∃i,i<n ∧ l i=true ∧ w i=0 := by
  obtain ⟨i,g,h⟩ := (any_ok n _).mp b
  obtain ⟨e,x⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨i,g,e,of_decide_eq_true x⟩

theorem waste_law : WasteLaw := by
  intro k n w l veto
  let seen := fun i => l i && !Wrong w i
  have cover : Supply k (fun x => !Skip n w l x) n seen w := by
    intro x _ h
    have e : Skip n w l x=false := by change (!Skip n w l x)=true at h;simpa using h
    obtain ⟨i,g,y,v⟩ := (missing_law _ _ _ _).mp e
    change l i=true at y;change w i=x+1 at v
    exact ⟨i,g,show seen i=true by simp [seen,Wrong,y,v,sameN,zero],v⟩
  have count := (supply_law _ _ _ _).mp ⟨w,cover⟩
  have needed := complement k (Skip n w l)
  have r := diff (show EveryQuote.Sub n seen l from fun _ _ z => ((Bool.and_eq_true _ _).mp z).1)
  obtain ⟨i,g,z,x⟩ := bad_index veto
  have pos : (l i && !seen i)=true := by simp [seen,z,x,Wrong,sameN,zero]
  have lo := rank_lt (s:=fun j => l j && !seen j) g pos
  have lim := bounded n l
  change k+(n-size n l)+1≤n+size k (Skip n w l)
  unfold leN at count
  omega

theorem seven_law : SevenLaw := by
  rintro k n w mode ⟨l,p,a,_,e⟩
  obtain ⟨_,x,y,z⟩ := (decode_law k n w l p a lit lit lit off).mp e
  have space : Free n l+a<Gaps k n w l := of_decide_eq_true x
  have cost : p<Bad n w := of_decide_eq_true y
  have enough : ¬p+a<Missing k n w := of_decide_eq_false z
  have bound : Gaps k n w l≤Free n l+Missing k n w := gap_law _ _ _ _
  change 2≤Bad n w; omega

theorem nine_law : NineLaw := by
  rintro k n w mode ⟨l,p,a,_,e⟩
  obtain ⟨b,x,y,z⟩ := (decode_law k n w l p a lit off off lit).mp e
  have space : ¬Free n l+a<Gaps k n w l := of_decide_eq_false x
  have cost : ¬p<Bad n w := of_decide_eq_false y
  have short : p+a<Missing k n w := of_decide_eq_true z
  have bound : k+Free n l+1≤n+Gaps k n w l := waste_law _ _ _ _ b
  change Bad n w<Missing k n w ∧ k+Bad n w+2≤n+Missing k n w
  omega

theorem two_law : TwoLaw := by
  rintro k n w ⟨l,p,a,⟨_,_,cap⟩,e⟩
  obtain ⟨_,x,_,z⟩ := (decode_law k n w l p a off lit off off).mp e
  have space : Free n l+a<Gaps k n w l := of_decide_eq_true x
  have yes : p≤Free n l := cap rfl
  have enough : ¬p+a<Missing k n w := of_decide_eq_false z
  have bound : Gaps k n w l≤k := bounded k _
  change Missing k n w<k;omega

theorem single_law : SingleLaw := by
  intro n w i g h
  change w i=0 at h
  exact (any_ok _ _).mpr ⟨i,g,by simp [andB,Pin,sameN,Wrong,h,zero]⟩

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

theorem tighten_law : TightenLaw := by
  intro k n w l i g h ok
  change w i=0 at h
  have safe := (block_law _ _ _).mp ok
  have no : l i=false := by
    cases y : l i with
    | false => rfl
    | true =>
      have fail : Good w i=true := safe i g y
      simp [Good,notB,sameN,zero,h] at fail
  refine ⟨(any_ok _ _).mpr ⟨i,g,by simp [andB,Tighten,orB,sameN,Wrong,h,zero]⟩,?_,?_⟩
  · have e := toggle_size g no
    have b := bounded n (Tighten l i)
    unfold eqN Free minus successor; omega
  · apply sizes
    intro x _
    have left : Skip n w l x=false ↔ Skip n w (Tighten l i) x=false := by
      constructor
      · intro a;obtain ⟨j,r,on,t⟩ := (missing_law _ _ _ _).mp a
        exact (missing_law _ _ _ _).mpr ⟨j,r,(Bool.or_eq_true _ _).mpr (Or.inl on),t⟩
      · intro a;obtain ⟨j,r,on,t⟩ := (missing_law _ _ _ _).mp a
        rcases (Bool.or_eq_true _ _).mp on with p|p
        · exact (missing_law _ _ _ _).mpr ⟨j,r,p,t⟩
        · have eq : i=j := of_decide_eq_true p;subst j;change w i=x+1 at t;omega
    cases a : Skip n w l x <;> cases b : Skip n w (Tighten l i) x <;> simp [a,b] at left ⊢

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

private theorem no_lock (n w) : Blocked n w NoLock=false :=
  (block_law _ _ _).mpr (fun _ _ v => Bool.noConfusion (show false=true from v))

private theorem n_free (n : Nat) : Free n NoLock=n := by
  have z : size n NoLock=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [size,ih];rfl
  unfold Free minus;rw [z,Nat.sub_zero]

private theorem stock {k n w mode} (u : Probes k n w mode) : Stock k n w :=
  ⟨seven_law _ _ _ _ u.2.1,nine_law _ _ _ _ u.2.2⟩

theorem third_law : ThirdLaw := by
  intro k n w mode pre
  obtain ⟨old,p0,a0,_,yes⟩ := pre.2
  obtain ⟨i,g,_,bad⟩ := bad_index ((decode_law k n w old p0 a0 lit lit lit off).mp yes).1
  obtain ⟨l,p,a,⟨pn,ak,cap⟩,e⟩ := pre.1
  obtain ⟨safe,x,y,z⟩ := (decode_law k n w l p a off lit off off).mp e
  obtain ⟨veto,inc,eq⟩ := tighten_law k n w l i g bad safe
  have v : Gaps k n w l+Bad n w≤Free n l+Missing k n w := room_law _ _ _ _ ((block_law _ _ _).mp safe)
  have space : Free n l+a<Gaps k n w l := of_decide_eq_true x
  have ok : ¬p<Bad n w := of_decide_eq_false y
  have bothOK : ¬p+a<Missing k n w := of_decide_eq_false z
  have large : Gaps k n w l≤k := bounded k _
  have one : Free n l=Free n (Tighten l i)+1 := inc
  have same : Gaps k n w l=Gaps k n w (Tighten l i) := eq
  unfold leN at pn ak
  refine ⟨Tighten l i,p-1,a+1,⟨by unfold leN;omega,by unfold leN;omega,?_⟩,?_⟩
  · intro m;have q : p≤Free n l := cap m;unfold leN;omega
  · change Score k n w (Tighten l i) (p-1) (a+1)=Pack true true false false
    apply score_at veto <;> simp <;> omega

private theorem wide {k n w mode} (pre : Probes k n w mode) (h f g : Bool) :
    Reach k n w mode (Pack h false f g) := by
  have a : 2≤Bad n w ∧ Bad n w<Missing k n w ∧ k+Bad n w+2≤n+Missing k n w := stock pre
  have m : Missing k n w≤k := bounded k _
  have b : Bad n w≤n := bounded n _
  have zone : ∃l,Blocked n w l=h ∧ (mode=true → Bad n w≤Free n l) ∧
      Gaps k n w l≤Free n l+(Missing k n w-Bad n w-1) := by
    cases h with
    | false =>
      have u : Gaps k n w NoLock≤k := bounded k _
      exact ⟨NoLock,no_lock _ _,by rw [n_free];omega,by rw [n_free];omega⟩
    | true =>
      obtain ⟨l,p,v,⟨_,_,cap⟩,e⟩ := pre.2.2
      obtain ⟨blocked,x,y,z⟩ := (decode_law k n w l p v lit off off lit).mp e
      have s : ¬Free n l+v<Gaps k n w l := of_decide_eq_false x
      have t : ¬p<Bad n w := of_decide_eq_false y
      have u : p+v<Missing k n w := of_decide_eq_true z
      exact ⟨l,blocked,fun eq => Nat.le_trans (Nat.le_of_not_lt t) (cap eq),by omega⟩
  obtain ⟨l,veto,cap,space⟩ := zone
  let p := if f then Bad n w-1 else Bad n w
  let u := if g then Missing k n w-Bad n w-1 else Missing k n w
  refine ⟨l,p,u,⟨?_,?_,?_⟩,score_at veto ?_ ?_ ?_⟩
  · unfold leN p;split <;> omega
  · unfold leN u;split <;> omega
  · intro on;have t := cap on;unfold leN p;split <;> omega
  · simp;unfold u;split <;> omega
  · cases f <;> simp [p] <;> omega
  · cases f <;> cases g <;> simp [p,u] <;> omega

private theorem tight {k n w mode} (pre : Probes k n w mode) (h f : Bool) :
    Reach k n w mode (Pack h true f true) := by
  have yes : Reach k n w mode (Pack h true false false) := by
    cases h with
    | false => exact pre.1
    | true => exact third_law _ _ _ _ ⟨pre.1,pre.2.1⟩
  obtain ⟨l,p,a,⟨pn,ak,cap⟩,e⟩ := yes
  obtain ⟨veto,x,y,_⟩ := (decode_law _ _ _ _ _ _ _ _ _ _).mp e
  have space : Free n l+a<Gaps k n w l := of_decide_eq_true x
  have cost : ¬p<Bad n w := of_decide_eq_false y
  have b : 2≤Bad n w ∧ Bad n w<Missing k n w ∧ k+Bad n w+2≤n+Missing k n w := stock pre
  let q := if f then Bad n w-1 else Bad n w
  let v := min a (Missing k n w-Bad n w-1)
  unfold leN at pn ak
  refine ⟨l,q,v,⟨?_,?_,?_⟩,score_at veto ?_ ?_ ?_⟩
  · unfold leN q;split <;> omega
  · unfold leN v;omega
  · intro on;have t : p≤Free n l := cap on;unfold leN q;split <;> omega
  · simp;unfold v;omega
  · cases f <;> simp [q] <;> omega
  · simp;unfold q v;split <;> omega

private theorem word (z : Nat) (h : z<16) : ∃a b c d, z=Pack a b c d := by
  have all : ∀x : Fin 16, ∃a b c d,x.val=Pack a b c d := by decide +kernel
  exact all ⟨z,h⟩

theorem gate_law : GateLaw := by
  intro k n w mode
  constructor
  · intro all
    exact ⟨(all two).mpr ⟨by change 2<16;decide,by change (2:Nat)≠6;decide⟩,
      (all Seven).mpr ⟨by change 7<16;decide,by change (7:Nat)≠6;decide⟩,
      (all Nine).mpr ⟨by change 9<16;decide,by change (9:Nat)≠6;decide⟩⟩
  · intro pre z
    refine ⟨only_law _ _ _ _ _,?_⟩
    rintro ⟨small,ne⟩
    obtain ⟨h,d,f,g,e⟩ := word z small
    subst z
    cases d with
    | false => exact wide pre h f g
    | true =>
      cases g with
      | true => exact tight pre h f
      | false =>
        cases h <;> cases f
        · exact pre.1
        · exact False.elim (ne rfl)
        · exact third_law _ _ _ _ ⟨pre.1,pre.2.1⟩
        · exact pre.2.1

private theorem every_good (k n w) : Gaps k n w (Good w)=Missing k n w := by
  apply sizes
  intro x _
  have hit : Skip n w (Good w) x=false ↔ Skip n w AllSlots x=false := by
    constructor
    · intro yes
      obtain ⟨i,l,_,e⟩ := (missing_law _ _ _ _).mp yes
      exact (missing_law _ _ _ _).mpr ⟨i,l,rfl,e⟩
    · intro yes
      obtain ⟨i,l,_,e⟩ := (missing_law _ _ _ _).mp yes
      change w i=x+1 at e
      exact (missing_law _ _ _ _).mpr ⟨i,l,show Good w i=true by simp [Good,notB,sameN,e,zero],e⟩
  cases a : Skip n w (Good w) x <;> cases b : Skip n w AllSlots x <;> simp [a,b] at hit ⊢

private theorem enough_free (n w) : Free n (Good w)=Bad n w := by
  have e : size n (Good w)+Bad n w=n := complement n (Wrong w)
  change n-size n (Good w)=Bad n w
  omega

private theorem all_size (n : Nat) : size n AllSlots=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size,ih];rfl

private theorem any_bad {n w} (h : 2≤Bad n w) :
    ∃i,i<n ∧ w i=0 := by
  have p : 0<size n (Wrong w) := Nat.lt_of_lt_of_le (by decide : 0<2) h
  have aux : ∀m,0<size m (Wrong w) → ∃i,i<m ∧ w i=0 := by
    intro m
    induction m with
    | zero => exact fun e => False.elim (Nat.lt_irrefl _ e)
    | succ m ih =>
      intro e
      rw [size] at e
      cases b : Wrong w m with
      | true => exact ⟨m,Nat.lt_succ_self _,of_decide_eq_true b⟩
      | false =>
        simp [b] at e
        obtain ⟨i,l,z⟩ := ih e
        exact ⟨i,Nat.lt_succ_of_lt l,z⟩
  exact aux n p

theorem file_law : FileLaw := by
  intro k n w
  apply Iff.trans (gate_law _ _ _ _)
  constructor
  · exact stock
  · rintro ⟨a,b,c⟩
    change 2≤Bad n w at a
    change Bad n w<Missing k n w at b
    change k+Bad n w+2≤n+Missing k n w at c
    have lim : Missing k n w≤k := bounded k _
    obtain ⟨i,l,z⟩ := any_bad a
    have none := no_lock n w
    have good : Blocked n w (Good w)=false := (block_law _ _ _).mpr (fun _ _ e => e)
    have all : Blocked n w AllSlots=true := (any_ok _ _).mpr
      ⟨i,l,by simp [andB,AllSlots,lit,Wrong,sameN,z,zero]⟩
    have f : Free n AllSlots=0 := by unfold Free minus;rw [all_size];omega
    have q : Gaps k n w (Good w)=Missing k n w := every_good k n w
    have r := enough_free n w
    obtain ⟨veto,t,_⟩ := tighten_law k n w NoLock i l z none
    have pin : Free n (Tighten NoLock i)+1=n := Eq.trans (Eq.symm t) (n_free _)
    have g : Gaps k n w (Tighten NoLock i)≤k := bounded k _
    have miss : Gaps k n w AllSlots=Missing k n w := rfl
    have cap : ∀s p v,p≤n → v≤k → Budgeted k n s off p v :=
      fun _ _ _ pn uk => ⟨pn,uk,fun e => Bool.noConfusion (show false=true from e)⟩
    refine ⟨⟨Good w,Bad n w+1,Missing k n w-Bad n w-1,cap _ _ _ (by omega) (by omega),?_⟩,
      ⟨AllSlots,Bad n w-1,Missing k n w-Bad n w+1,cap _ _ _ (by omega) (by omega),?_⟩,
      ⟨Tighten NoLock i,Bad n w,Missing k n w-Bad n w-1,cap _ _ _ (by omega) (by omega),?_⟩⟩
    · exact score_at (h:=false) (d:=true) (f:=false) (g:=false) good
        (by simp;omega) (by simp) (by simp;omega)
    · exact score_at (h:=true) (d:=true) (f:=true) (g:=false) all
        (by simp;omega) (by simp;omega) (by simp;omega)
    · exact score_at (h:=true) (d:=false) (f:=false) (g:=true) veto
        (by simp;omega) (by simp) (by simp;omega)

theorem pair_law : PairLaw := by
  intro k n w
  refine ⟨fun h => ((gate_law _ _ _ _).mp h).2,?_⟩
  rintro ⟨s,t⟩
  exact (file_law _ _ _).mpr ⟨seven_law _ _ _ _ s,nine_law _ _ _ _ t⟩

private theorem blank_val {k i} : Blanks k i = if i<2 then 0 else k+1 := by
  by_cases h : i<2 <;> simp [Blanks,below,choose,two,zero,successor,h]

private theorem one_val {k i} : OneWitness k i = if i=2 then 1 else if i<2 then 0 else k+1 := by
  by_cases h : i=2 <;> simp [OneWitness,sameN,two,one,choose,blank_val,h]

private theorem pair_bad (n : Nat) (w : View) (g : 2≤n)
    (y : ∀i,w i=0 ↔ i<2) : Bad n w=2 := by
  have f : ∀i,Wrong w i=(decide (i<2)) := by
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Wrong,sameN,zero,decide_eq_true_eq,y]
  unfold Bad
  rw [sizes n _ _ (fun i _ => f i)]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=1
    · subst n;rfl
    rw [size,ih (by omega)]
    simp [show ¬n<2 by omega]

private theorem all_gaps {k n w l}
    (empty : ∀ i,i<n → l i=true → w i=0 ∨ k<w i) : Gaps k n w l=k := by
  have gaps : ∀x,x<k → Skip n w l x=true := by
    intro x g
    cases a : Skip n w l x with
    | true => rfl
    | false =>
      obtain ⟨i,h,e,b⟩ := (missing_law _ _ _ _).mp a
      change w i=x+1 at b
      have c := empty i h e
      omega
  exact Eq.trans (sizes k (Skip n w l) AllSlots gaps) (all_size _)

theorem blank_law : BlankLaw := by
  intro k n f g
  change 3≤k at f;change 4≤n at g
  have b : Bad n (Blanks k)=2 := pair_bad n _ (by omega)
    (fun i => by rw [blank_val];split <;> omega)
  have m : Missing k n (Blanks k)=k := by
    apply all_gaps
    intro i _ _;rw [blank_val];split <;> omega
  apply (file_law _ _ _).mpr
  change 2≤Bad n (Blanks k) ∧ Bad n (Blanks k)<Missing k n (Blanks k) ∧
    k+Bad n (Blanks k)+2≤n+Missing k n (Blanks k)
  omega

theorem simple_law : SimpleLaw := by
  intro k n
  constructor
  · rintro ⟨w,h⟩
    have p : 2≤Bad n w ∧ Bad n w<Missing k n w ∧ k+Bad n w+2≤n+Missing k n w :=
      (file_law k n w).mp h
    have m : Missing k n w≤k := bounded k _
    change 3≤k ∧ 4≤n;omega
  · rintro ⟨a,b⟩
    exact ⟨_,blank_law k n a b⟩

private theorem one_missing (k n : Nat) (_g : 4≤k) (r : 5≤n) :
    Missing k n (OneWitness k) = k-1 := by
  let mask := Skip n (OneWitness k) AllSlots
  have e : mask 0=false := (missing_law _ _ _ _).mpr
    ⟨2,by change 2<n;omega,rfl,rfl⟩
  have tail : ∀i,i<k → 0<i → mask i=true := by
    intro i l x
    cases v : mask i with
    | true => rfl
    | false =>
      obtain ⟨j,_,_,z⟩ := (missing_law _ _ _ _).mp v
      change OneWitness k j=i+1 at z
      rw [one_val] at z
      split at z <;> first | omega | (split at z <;> omega)
  have cnt : ∀a,a≤k → size a mask=a-1 := by
    intro a
    induction a with
    | zero => exact fun _ => rfl
    | succ a ih =>
      intro l
      rw [size,ih (by omega)]
      by_cases z : a=0
      · subst a;rw [e];rfl
      rw [tail a l (by omega)];simp;omega
  exact cnt k (Nat.le_refl _)

private theorem after_three {n} (g : 3≤n) : Free n (After 3)=3 := by
  have h : ∀a,3≤a → size a (After 3)=a-3 := by
    intro a
    induction a with
    | zero => intro p;omega
    | succ a ih =>
      intro p
      by_cases z : a=2
      · subst a;rfl
      have y : After 3 a=true := by simp [After,notB,below,show ¬a<3 by omega]
      rw [size,ih (by omega),y];simp;omega
  unfold Free minus;rw [h _ g];omega

private theorem except_free {n} (g : 3≤n) : Free n ExceptThird=1 := by
  have h : ∀a,3≤a → size a ExceptThird=a-1 := by
    intro a
    induction a with
    | zero => intro p;omega
    | succ a ih =>
      intro p
      by_cases z : a=2
      · subst a;rfl
      have y : ExceptThird a=true := by simp [ExceptThird,notB,sameN,two,z]
      rw [size,ih (by omega),y];simp;omega
  unfold Free minus;rw [h _ g];omega

theorem witness_law : WitnessLaw := by
  intro k n a b
  change 4≤k at a;change 5≤n at b
  let w := OneWitness k
  have bad : Bad n w=2 := by
    apply pair_bad _ _ (by omega)
    intro i;unfold w;rw [one_val];split <;> first | omega | (split <;> omega)
  have miss : Missing k n w=k-1 := one_missing k n a b
  have gap : ∀l : Mark,l 2=false → Gaps k n w l=k := by
    intro l h
    apply all_gaps
    intro i _ y
    have ne : i≠2 := fun g => by subst i;simp [h] at y
    unfold w;rw [one_val,ite_eq_right ne];split <;> omega
  have zeroBad : w 0=0 := rfl
  have z : 0<n := by omega
  have after : Blocked n w (After 3)=false := by
    apply (block_law _ _ _).mpr
    intro i _ y
    have ge : ¬i<3 := of_decide_eq_false (show below i 3=false by
      change (!below i 3)=true at y
      simpa using y)
    have large : w i=k+1 := by unfold w;rw [one_val,ite_eq_right (by omega),ite_eq_right (by omega)]
    change Good w i=true
    simp [Good,notB,sameN,zero,large]
  have on : Blocked n w ExceptThird=true := (any_ok n _).mpr ⟨0,z,rfl⟩
  obtain ⟨locked,slots,_⟩ := tighten_law k n w NoLock 0 z zeroBad (no_lock _ _)
  have r : Free n (Tighten NoLock 0)+1=n := Eq.trans (Eq.symm slots) (n_free _)
  have cap : ∀l p u,p≤n → u≤k → p≤Free n l → Budgeted k n l lit p u :=
    fun _ _ _ pn uk f => ⟨pn,uk,fun _ => f⟩
  have t : Free n (After 3)=3 := after_three (by omega)
  have u : Free n ExceptThird=1 := except_free (by omega)
  have d := gap (After 3) rfl
  have e := gap ExceptThird rfl
  have f : Gaps k n w (Tighten NoLock 0)≤k := bounded k _
  apply (gate_law _ _ _ _).mpr
  change Probes k n w lit
  refine ⟨⟨After 3,3,k-4,cap _ _ _ (by omega) (by omega) (by omega),?_⟩,
    ⟨ExceptThird,1,k-2,cap _ _ _ (by omega) (by omega) (by omega),?_⟩,
    ⟨Tighten NoLock 0,2,k-4,cap _ _ _ (by omega) (by omega) (by omega),?_⟩⟩
  · exact score_at (h:=false) (d:=true) (f:=false) (g:=false) after
      (by simp;omega) (by simp;omega) (by simp;omega)
  · exact score_at (h:=true) (d:=true) (f:=true) (g:=false) on
      (by simp;omega) (by simp;omega) (by simp;omega)
  · exact score_at (h:=true) (d:=false) (f:=false) (g:=true) locked
      (by simp;omega) (by simp;omega) (by simp;omega)

theorem usable_law : UsableLaw := by
  intro k n
  constructor
  · rintro ⟨w,h⟩
    have pre := (gate_law _ _ _ _).mp h
    have p : 2≤Bad n w ∧ Bad n w<Missing k n w ∧ k+Bad n w+2≤n+Missing k n w := stock pre
    have t : Missing k n w<k := two_law _ _ _ pre.1
    change 4≤k ∧ 5≤n;omega
  · rintro ⟨a,b⟩
    exact ⟨_,witness_law k n a b⟩

theorem control_law : ControlLaw := by
  refine ⟨blank_law _ _ (Nat.le_refl _) (Nat.le_refl _),?_⟩
  intro yes
  have bad : 4≤3 := ((usable_law three four).mp ⟨_,yes⟩).1
  omega

end WarningFile
