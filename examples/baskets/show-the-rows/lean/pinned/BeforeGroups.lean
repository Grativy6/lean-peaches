import AllPairs

/-! A group rule requires some listed omission before a survivor. -/
namespace BeforeGroups
open RunNames LineItems EveryQuote DecisionTime AllPairs

def Focus : Nat → Nat → Nat → Menu → Mark → Nat → Prop :=
fun t k m d f i => both (FinalOnly t k m d f)
  (both (ltN i m) (eqB (f i) lit))

def Group : Nat → Mark → Mark → Prop :=
fun m f s => allN (fun j => implies (ltN j m)
  (implies (eqB (s j) lit) (eqB (f j) off)))

def Opposite : Mark → Mark :=
fun s x => notB (s x)

def Live : Mark → Mark → Mark :=
fun f s => Still f (Opposite s)

def Erase : Mark → Nat → Mark :=
fun s j x => andB (s x) (notB (sameN j x))

def Gate : Nat → Nat → Nat → Menu → Mark → Nat → Mark → Bool :=
fun t k m d f i s => Lock t k m d (Live f s) i

def EarlierOne : Nat → View → Nat → Mark → Prop :=
fun m r i s => someN (fun j =>
  both (ltN j m) (both (eqB (s j) lit) (ltN (r j) (r i))))

def Required : Nat → Nat → Nat → Menu → Mark → Nat → Mark → Prop :=
fun t k m d f i s => allMap (fun r => implies (Order m r)
  (implies (Ends t k m d r f) (EarlierOne m r i s)))

def Touches : Nat → Nat → Menu → Mark → Mark → Prop :=
fun t m d s a => someN (fun j =>
  both (ltN j m) (both (eqB (s j) lit) (Accept t d j a)))

def PrimeGroup : Nat → Nat → Nat → Menu → Mark → Nat → Mark → Prop :=
fun t k m d f i s => both (Group m f s)
  (both (eqB (Gate t k m d f i s) off)
    (allN (fun j => implies (ltN j m) (implies (eqB (s j) lit)
      (eqB (Gate t k m d f i (Erase s j)) lit)))))

def Avoid : Nat → Mark → Nat → Mark → View :=
fun m f i s => Probe m f i (Opposite s)

def Checks : Nat → Nat → Nat → Menu → Mark → Nat → View → Prop :=
fun t k m d f w r =>
  allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (eachMark (fun s => implies (Group m f s)
      (implies (leN (size m s) w) (implies (Required t k m d f i s)
        (EarlierOne m r i s)))))))

def ExactWidth : Nat → Nat → Nat → Menu → Mark → Nat → Prop :=
fun t k m d f w => allMap (fun r => implies (Order m r)
  (iffP (Ends t k m d r f) (Checks t k m d f w r)))

def Universal : Nat → Nat → Nat → Prop :=
fun t k w => allN (fun m => allMenu (fun d => eachMark (fun f =>
    implies (FinalOnly t k m d f) (ExactWidth t k m d f w))))

def Gallery : Nat → Nat → Menu :=
fun t k i x => andB (notB (sameN i zero)) (Specialists t k (minus i one) x)

def AllOthers : Mark :=
fun i => notB (sameN i zero)

def AvoidLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (both (Order m (Avoid m f i s))
      (both (deny (EarlierOne m (Avoid m f i s) i s))
        (iffP (Ends t k m d (Avoid m f i s) f)
          (eqB (Gate t k m d f i s) lit))))))))))))

def GroupLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (iffP (Required t k m d f i s) (eqB (Gate t k m d f i s) off))))))))))

def TouchLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (iffP (Required t k m d f i s)
      (eachMark (fun a => implies (Alone t k m d f i a) (Touches t m d s a))))))))))))

def SubLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (Group m f s)
    (implies (Required t k m d f i s)
      (someRead (fun u => both (EveryQuote.Sub m u s) (PrimeGroup t k m d f i u))))))))))))

def PrivateLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s => allN (fun j =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
    (implies (ltN j m) (implies (eqB (s j) lit)
       (someN (fun b => both (ltN b (Ways t k))
        (both (Accept t d j (Trim t k d i b))
          (allN (fun x => implies (ltN x m) (implies (eqB (s x) lit)
            (implies (Accept t d x (Trim t k d i b)) (eqN x j)))))))))))))))))))

def OneLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s => allN (fun j => eachMark (fun u =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
   (implies (ltN j m) (implies (eqB (f j) lit) (implies (Group m f u)
    (implies (Required t k m d f j u)
      (implies (deny (EarlierOne m (Avoid m f i s) j u))
        (both (eqN j i) (allN (fun x => implies (ltN x m) (eqB (u x) (s x))))))))))))))))))))

def RemovalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
   (deny (Ends t k m d (Avoid m f i s) f))))))))))

def CompleteLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun r =>
  implies (FinalOnly t k m d f) (implies (Order m r)
    (iffP (Ends t k m d r f)
     (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
       (eachMark (fun s => implies (PrimeGroup t k m d f i s) (EarlierOne m r i s))))))))))))))

def DepthLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun w =>
  implies (FinalOnly t k m d f)
    (iffP (ExactWidth t k m d f w)
     (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
       (eachMark (fun s => implies (PrimeGroup t k m d f i s) (leN (size m s) w)))))))))))))

def LimitLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (Focus t k m d f i) (implies (PrimeGroup t k m d f i s)
    (leN (size m s) (Ways t k))))))))))

def GalleryLaw : Prop :=
allN (fun t => allN (fun k =>
  both (Focus t k (successor (Ways t k)) (Gallery t k) FirstOnly zero)
  (both (PrimeGroup t k (successor (Ways t k)) (Gallery t k) FirstOnly zero AllOthers)
    (eqN (size (successor (Ways t k)) AllOthers) (Ways t k)))))

def UniversalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun w =>
  iffP (Universal t k w) (leN (Ways t k) w))))

def SeventeenLaw : Prop :=
both (eqN (Ways seventeen two) (times seventeen (power three)))
  (both (Universal seventeen two (times seventeen (power three)))
    (deny (Universal seventeen two (minus (times seventeen (power three)) one))))

def PairsLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun r =>
  implies (FinalOnly t k m d f)
    (iffP (Checks t k m d f one r) (PassesPairs t k m d f r))))))))

def BridgeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f)
    (iffP (ExactWidth t k m d f one) (TrustPairs t k m d f)))))))

private theorem gone (f s : Mark) (i : Nat) :
    Live f s i=false ↔ f i=false ∧ s i=false := by
  simp [Live,Still,Opposite,orB,notB]

private theorem differs {m i j : Nat} {f s : Mark}
    (y : Group m f s) (a : f i=true) (l : j<m) (b : s j=true) : i≠j := by
  intro e
  subst j
  exact Bool.noConfusion (Eq.trans a.symm (y i l b))

theorem avoid_law : AvoidLaw := by
  rintro t k m d f i s ⟨ok,hi,on⟩ g
  refine ⟨order_law _ _,?_,?_⟩
  · rintro ⟨j,hj,member,l⟩
    have ne := differs g on hj member
    have a : Opposite s j=true := ((probe_law m f i (Opposite s) j hi hj ne).mp l).2
    change s j=true at member
    simp [Opposite,notB,member] at a
  · have test := access_law t k m d f i (Opposite s) ok hi
    exact ⟨fun x => test.mp x on,fun v => test.mpr (fun _ => v)⟩

theorem group_law : GroupLaw := by
  intro t k m d f i s focus valid
  obtain ⟨ord,none,route⟩ := avoid_law t k m d f i s focus valid
  constructor
  · intro must
    change Gate t k m d f i s=false
    cases a : Gate t k m d f i s with
    | false => rfl
    | true => exact False.elim (none (must _ ord (route.mpr a)))
  · intro failed r legal out
    obtain ⟨a,⟨l,p,only⟩,earlier⟩ :=
      ((receipt_law _ _ _ _ _ _ legal).mp out).2 i focus.2.1 focus.2.2
    obtain ⟨j,hj,ne,live,other⟩ := replacement_law _ _ _ _ _ _ _ failed l p
    have sx : s j=true := by
      have no : f j=false := only _ hj ne other
      change Live f s j=true at live
      simpa [Live,Still,Opposite,orB,notB,no] using live
    exact ⟨j,hj,sx,earlier _ hj ne other⟩

theorem touch_law : TouchLaw := by
  intro t k m d f i s focus valid
  constructor
  · rintro must a ⟨l,p,only⟩
    have failed := (group_law _ _ _ _ _ _ _ focus valid).mp must
    obtain ⟨j,hj,ne,live,other⟩ := replacement_law _ _ _ _ _ _ _ failed l p
    have no : f j=false := only _ hj ne other
    change Live f s j=true at live
    refine ⟨j,hj,?_,other⟩
    simpa [Live,Still,Opposite,orB,notB,no,eqB,lit] using live
  · intro meet r legal out
    obtain ⟨a,sole,early⟩ := ((receipt_law _ _ _ _ _ _ legal).mp out).2 i focus.2.1 focus.2.2
    obtain ⟨j,hj,h,p⟩ := meet a sole
    exact ⟨j,hj,h,early j hj (differs valid focus.2.2 hj h) p⟩

private theorem erased {m : Nat} {s f : Mark} (g : Group m f s) (j : Nat) :
    Group m f (Erase s j) :=
  fun i hi y => g i hi ((Bool.and_eq_true _ _).mp y).1

private theorem erase_size {m j : Nat} {s : Mark} (l : j<m) (on : s j=true) :
    size m (Erase s j)<size m s := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [size,size]
    by_cases e : j=m
    · subst j
      have same : size m (Erase s m)=size m s := by
        have point : ∀i,i<m → Erase s m i=s i := by
          intro i hi
          simp [Erase,andB,sameN,notB,Nat.ne_of_gt hi]
        suffices all : ∀k,k≤m → size k (Erase s m)=size k s from all m (Nat.le_refl _)
        intro k
        induction k with
        | zero => intro _;rfl
        | succ k u =>
          intro km;rw [size,size,point k km,u (by omega)]
      rw [same,show Erase s m m=false by simp [Erase,andB,notB,sameN],on];simp
    · have lt := ih (by omega)
      have same : Erase s j m=s m := by simp [Erase,andB,notB,sameN,e]
      rw [same];omega

theorem sub_law : SubLaw := by
  intro t k m d f i s focus valid req
  suffices aux : ∀n,∀a:Mark,size m a≤n → Group m f a → Required t k m d f i a →
      ∃u,EveryQuote.Sub m u a ∧ PrimeGroup t k m d f i u from
    aux _ _ (Nat.le_refl _) valid req
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a l g y
    by_cases cut : ∃j,j<m ∧ a j=true ∧ Gate t k m d f i (Erase a j)=false
    · obtain ⟨j,hj,has,lose⟩ := cut
      have smaller := Nat.lt_of_lt_of_le (erase_size hj has) l
      obtain ⟨u,x,c⟩ := ih _ smaller _ (Nat.le_refl _) (erased g j)
        ((group_law _ _ _ _ _ _ _ focus (erased g j)).mpr lose)
      exact ⟨u,fun p hp v => ((Bool.and_eq_true _ _).mp (x p hp v)).1,c⟩
    · refine ⟨a,fun _ _ x => x,g,(group_law _ _ _ _ _ _ _ focus g).mp y,?_⟩
      intro j hj on
      change Gate t k m d f i (Erase a j)=true
      cases e : Gate t k m d f i (Erase a j) with
      | true => rfl
      | false => exact False.elim (cut ⟨j,hj,on,e⟩)

private theorem mono {n : Nat} {s u : Mark}
    (incl : ∀x,x<n → s x=true → u x=true) : size n s≤size n u := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have old := ih fun i hi => incl i (Nat.lt_succ_of_lt hi)
    have end' := incl n (Nat.lt_succ_self _)
    rw [size,size]
    cases v : s n <;> cases z : u n <;> simp [v,z] at end' ⊢ <;> omega


private theorem extension {t k : Nat} {d : Menu} {i b : Nat}
    (l : b<Ways t k) :
    size t (Trim t k d i b)≤k ∧ Accept t d i (Trim t k d i b) := by
  have bound : size t (Trim t k d i b)≤size t (card t k b) :=
    mono fun _ _ h => ((Bool.and_eq_true _ _).mp h).1
  have price : size t (card t k b)=min t k := size_law t k b l
  exact ⟨by omega,fun _ _ h => ((Bool.and_eq_true _ _).mp h).2⟩

theorem private_law : PrivateLaw := by
  intro t k m d f i s j focus essential hj has
  obtain ⟨a,lim,fits,only⟩ := (lock_law _ _ _ _ _ _).mp (essential.2.2 j hj has)
  obtain ⟨b,hb,sub⟩ := spread_law t k a lim
  have into : EveryQuote.Sub t a (Trim t k d i b) :=
    fun _ hx h => (Bool.and_eq_true _ _).mpr ⟨sub _ hx h,fits _ hx h⟩
  have exclusive : ∀x,x<m → s x=true → Accept t d x (Trim t k d i b) → x=j := by
    intro x hx hx' ok
    have ne := differs essential.1 focus.2.2 hx hx'
    have inactive := only x hx ne (fun _ l u => ok _ l (into _ l u))
    have e := ((gone _ _ _).mp inactive).2
    by_cases y : x=j
    · exact y
    · simp [Erase,andB,notB,sameN,Ne.symm y,hx'] at e
  obtain ⟨bound,u⟩ := extension (d:=d) (i:=i) hb
  obtain ⟨x,hx,ne,live,p⟩ := replacement_law _ _ _ _ _ _ _ essential.2.1 bound u
  have old : Accept t d x a := fun _ h y => p _ h (into _ h y)
  have off := ((gone _ _ _).mp (only _ hx ne old)).1
  have hasX : s x=true := by
    change Live f s x=true at live
    simpa [Live,Still,Opposite,orB,notB,off] using live
  have eq := exclusive _ hx hasX p
  subst x
  exact ⟨b,hb,p,exclusive⟩

private theorem behind {m i j x : Nat} {f s : Mark} (lx : x<m) (lj : j<m) (other : i≠j)
    (yes : f j=true) (no : f x=false) : Avoid m f i s x < Avoid m f i s j := by
  let v := Key f i (Opposite s)
  have ord := order_law m v
  have ne : x≠j := by rintro rfl;exact Bool.noConfusion (Eq.trans no.symm yes)
  have key : v x<v j := by
    by_cases e : x=i <;> cases d : Opposite s x <;>
      simp [v,Key,sameN,choose,Ne.symm other,yes,no,d,one,two,three,zero,e] <;> omega
  have lex : ∀a b, Earlier v a b=true ↔ v b<v a ∨ (v b=v a ∧ b<a) := by
    intro a b;simp [Earlier,orB,lower,andB,sameN]
  have small : Rank m v x≤Rank m v j := by
    apply mono;intro y _ e;rw [lex] at e ⊢;omega
  exact Nat.lt_of_le_of_ne small (fun e => ne (ord.2 _ _ lx lj e))

theorem one_law : OneLaw := by
  intro t k m d f i s j u focus essential hj keep valid need miss
  have eq : i=j := by
    by_cases x : i=j
    · exact x
    · obtain ⟨_,ord,out⟩ := (reach_law _ _ _ _ _).mp focus.1
      obtain ⟨y,hy,mem,_⟩ := need _ ord out
      exact False.elim (miss ⟨y,hy,mem,behind hy hj x keep (valid y hy mem)⟩)
  subst j
  have sub : EveryQuote.Sub m u s := by
    intro x hx mem
    change s x=true
    cases y : s x with
    | true => rfl
    | false =>
      have ne := differs valid focus.2.2 hx mem
      have before := (probe_law m f i (Opposite s) x focus.2.1 hx ne).mpr
        ⟨valid x hx mem,by simp [Opposite,notB,y,eqB,lit]⟩
      exact False.elim (miss ⟨x,hx,mem,before⟩)
  refine ⟨rfl,?_⟩
  intro x hx
  change u x=s x
  cases e : s x with
  | false =>
    cases v : u x with
    | false => rfl
    | true => exact Bool.noConfusion (Eq.trans e.symm (sub x hx v))
  | true =>
    obtain ⟨a,l,p,only⟩ := (lock_law _ _ _ _ _ _).mp (essential.2.2 x hx e)
    have sole : Alone t k m d f i a := ⟨l,p,fun y hy diff pass =>
      ((gone _ _ _).mp (only y hy diff pass)).1⟩
    obtain ⟨y,hy,member,pass⟩ := (touch_law _ _ _ _ _ _ _ focus valid).mp need _ sole
    have diff := differs valid focus.2.2 hy member
    have z := ((gone _ _ _).mp (only y hy diff pass)).2
    by_cases same : x=y
    · subst y;exact member
    · have holds : s y=true := sub y hy member
      simp [Erase,andB,notB,sameN,same,holds] at z

theorem removal_law : RemovalLaw := by
  intro t k m d f i s focus essential finish
  have yes := (avoid_law _ _ _ _ _ _ _ focus essential.1).2.2.mp finish
  exact Bool.noConfusion (Eq.trans (Eq.symm essential.2.1) yes)

theorem complete_law : CompleteLaw := by
  intro t k m d f r ok ord
  constructor
  · intro finish i hi kept s group
    exact (group_law _ _ _ _ _ _ _ ⟨ok,hi,kept⟩ group.1).mpr group.2.1 r ord finish
  · intro checks
    apply (receipt_law _ _ _ _ _ _ ord).mpr
    refine ⟨ok.1,?_⟩
    intro i hi kept
    let s := fun j => !f j && !decide (r j<r i)
    have valid : Group m f s := by
      intro j _ h
      have p := ((Bool.and_eq_true _ _).mp h).1
      simpa [eqB,off] using p
    have here : Focus t k m d f i := ⟨ok,hi,kept⟩
    have yes : Gate t k m d f i s=true := by
      cases v : Gate t k m d f i s with
      | true => rfl
      | false =>
        have req := (group_law _ _ _ _ _ _ _ here valid).mpr v
        obtain ⟨u,sub,c⟩ := sub_law _ _ _ _ _ _ _ here valid req
        obtain ⟨j,hj,on,before⟩ := checks i hi kept u c
        have late : s j=true := sub j hj on
        have l : r j<r i := before
        simp [s,l] at late
    obtain ⟨a,l,u,only⟩ := (lock_law _ _ _ _ _ _).mp yes
    refine ⟨a,⟨l,u,fun j hj diff p => ((gone _ _ _).mp (only _ hj diff p)).1⟩,?_⟩
    intro j hj diff p
    obtain ⟨off',abs⟩ := (gone _ _ _).mp (only _ hj diff p)
    simpa [s,off',ltN] using abs

theorem depth_law : DepthLaw := by
  intro t k m d f w ok
  constructor
  · intro enough i hi on s group
    have focus : Focus t k m d f i := ⟨ok,hi,on⟩
    have ord := (avoid_law _ _ _ _ _ _ _ focus group.1).1
    apply Nat.le_of_not_gt
    intro big
    apply removal_law _ _ _ _ _ _ _ focus group
    apply (enough _ ord).mpr
    intro j hj held u valid l req
    apply Classical.byContradiction
    intro missing
    have e := (one_law _ _ _ _ _ _ _ _ _ focus group hj held valid req missing).2
    have small : size m s≤size m u :=
      mono fun x hx p => Eq.trans (e x hx) p
    exact Nat.not_lt_of_ge (Nat.le_trans small l) big
  · intro max' r ord
    constructor
    · exact fun done _ _ _ _ _ _ required => required r ord done
    · intro passes
      apply (complete_law _ _ _ _ _ _ ok ord).mpr
      intro i hi kept s group
      exact passes i hi kept s group.1 (max' i hi kept s group)
        ((group_law _ _ _ _ _ _ _ ⟨ok,hi,kept⟩ group.1).mpr group.2.1)

private theorem find_member {m : Nat} {s : Mark} (j : Nat) (l : j<size m s) :
    ∃x,x<m ∧ s x=true ∧ size x s=j := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ m ih =>
    rw [size] at l
    by_cases e : j<size m s
    · obtain ⟨x,hx,p⟩ := ih e;exact ⟨x,by omega,p⟩
    · cases v : s m with
      | true => exact ⟨m,by omega,v,by simp [v] at l;omega⟩
      | false => simp [v] at l;contradiction

theorem limit_law : LimitLaw := by
  intro t k m d f i s focus group
  let owns := fun j b => b<Ways t k ∧ ∃x,x<m ∧ s x=true ∧ size x s=j ∧
    Accept t d x (Trim t k d i b) ∧
    ∀y,y<m → s y=true → Accept t d y (Trim t k d i b) → y=x
  have can : ∀j,∃b,j<size m s → owns j b := by
    intro j
    by_cases l : j<size m s
    · obtain ⟨x,hx,on,id⟩ := find_member j l
      obtain ⟨b,hb,y,a⟩ := private_law _ _ _ _ _ _ _ _ focus group hx on
      exact ⟨b,fun _ => ⟨hb,x,hx,on,id,y,a⟩⟩
    · exact ⟨0,fun v => False.elim (l v)⟩
  let p := fun j => Classical.choose (can j)
  have data : ∀j,j<size m s → owns j (p j) := fun j => Classical.choose_spec (can j)
  apply (capacity_law _ _).mp
  refine ⟨p,fun j l => (data _ l).1,(label_law _ _).mpr ?_⟩
  intro j z lj lz eq
  obtain ⟨_,x,hx,y,id,pass,_⟩ := data j lj
  obtain ⟨_,a,_,_,v,_,unique⟩ := data z lz
  change p j=p z at eq
  rw [eq] at pass
  have e := unique x hx y pass
  subst a
  exact Eq.trans id.symm v

private theorem broad_ok (t k : Nat) (a : Mark) : Accept t (Gallery t k) 0 a := by
  intro x _ _
  simp [eqB,lit,Support,Gallery,andB,notB,zero,sameN]

private theorem match_specialist (t k i : Nat) (a : Mark) :
    Accept t (Gallery t k) (i+1) a ↔ Accept t (Specialists t k) i a := by
  unfold Accept EveryQuote.Sub Support
  simp [Gallery,zero,one,minus,sameN,andB,notB]

private theorem gallery_ready (t k : Nat) :
    FinalOnly t k (Ways t k+1) (Gallery t k) FirstOnly := by
  constructor
  · intro a _ _
    exact ⟨0,Nat.zero_lt_succ _,rfl,broad_ok _ _ _⟩
  · intro i _ on
    have e : i=0 := of_decide_eq_true on
    subst i
    have cost : size t (fun _ => false)=0 := by
      have empty : ∀n,size n (fun _ => false)=0 := by intro n;induction n <;> simp_all [size]
      exact empty t
    refine ⟨fun _ => false,Nat.le_trans (Nat.le_of_eq cost) (Nat.zero_le _),broad_ok _ _ _,?_⟩
    intro j _ ne _
    have diff : j≠0 := Ne.symm ne
    simp [FirstOnly,zero,sameN,eqB,off,diff]

private theorem all_other_size (n : Nat) : size (n+1) AllOthers=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [size,ih]
    simp [AllOthers,sameN,zero,notB]

theorem gallery_law : GalleryLaw := by
  intro t k
  have focus : Focus t k (Ways t k+1) (Gallery t k) FirstOnly zero :=
    ⟨gallery_ready t k,Nat.zero_lt_succ _,rfl⟩
  have valid : Group (Ways t k+1) FirstOnly AllOthers := by
    intro j _ has
    simpa [eqB,lit,off,AllOthers,FirstOnly,notB] using has
  obtain ⟨necessary,equal⟩ := EveryQuote.sharp_law t k
  refine ⟨focus,⟨valid,?_,?_⟩,all_other_size _⟩
  · change Lock t k (Ways t k+1) (Gallery t k) (Live FirstOnly AllOthers) zero=false
    cases e : Lock t k (Ways t k+1) (Gallery t k) (Live FirstOnly AllOthers) zero with
    | false => rfl
    | true =>
      obtain ⟨a,l,_,unique⟩ := (lock_law _ _ _ _ _ _).mp e
      obtain ⟨j,hj,y⟩ := (equal a l).mpr ⟨0,Nat.zero_lt_succ _,fun _ _ _ => rfl⟩
      have absent := ((gone _ _ _).mp (unique (j+1) (Nat.succ_lt_succ hj)
        (show 0≠j+1 by omega) ((match_specialist t k j a).mpr y))).2
      simp [AllOthers,sameN,zero,notB] at absent
  · intro j hj mem
    cases j with
    | zero => exact Bool.noConfusion (show false=true from mem)
    | succ j =>
      obtain ⟨a,l,_,only⟩ := necessary j (Nat.lt_of_succ_lt_succ hj)
      apply (lock_law _ _ _ _ _ _).mpr
      refine ⟨a,l,broad_ok _ _ _,?_⟩
      intro x hx diff pass
      cases x with
      | zero => exact False.elim (diff rfl)
      | succ x =>
        have eq : j=x := only x (Nat.lt_of_succ_lt_succ hx) ((match_specialist _ _ _ _).mp pass)
        subst x
        simp [Live,Still,FirstOnly,notB,sameN,zero,Opposite,Erase,andB,orB,off,eqB]

theorem universal_law : UniversalLaw := by
  intro t k w
  constructor
  · intro all
    obtain ⟨focus,essential,size'⟩ := gallery_law t k
    have upper : size (Ways t k+1) AllOthers≤w :=
      (depth_law _ _ _ _ _ _ focus.1).mp (all _ _ _ focus.1) 0 focus.2.1 rfl _ essential
    exact Nat.le_trans (Nat.le_of_eq (Eq.symm size')) upper
  · intro price m d f ok
    apply (depth_law _ _ _ _ _ _ ok).mpr
    intro i hi on s essential
    exact Nat.le_trans (limit_law _ _ _ _ _ i s ⟨ok,hi,on⟩ essential) price

theorem seventeen_law : SeventeenLaw := by
  have eq := (EveryQuote.example_law).1
  refine ⟨eq,(universal_law _ _ _).mpr (Nat.le_of_eq eq),?_⟩
  intro bad
  have fail : 136≤135 := (universal_law _ _ _).mp bad
  omega
private theorem unit_size (i m : Nat) :
    size m (fun j => sameN j i)≤1 := by
  have cost : size m (fun _ => false)=0 := by induction m <;> simp_all [size]
  have add : ∀n,size n (fun j => sameN j i || false) ≤ size n (fun _ => false)+1 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [size,size]
      by_cases e : n=i
      · subst i
        have lt : size n (fun j => sameN j n || false) ≤ size n (fun _ => false) := by
          apply mono
          intro x l h
          simp [sameN,Nat.ne_of_lt l] at h
        simp [sameN] at lt ⊢;omega
      · have eq : sameN n i=false := by simp [sameN,e]
        rw [eq];simp at ih ⊢;omega
  simpa [cost] using add m

private theorem nonempty {m i : Nat} {s : Mark} (l : i<m) (yes : s i=true) : 0<size m s := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [size]
    by_cases e : i=m
    · subst i;simp [yes]
    · have := ih (by omega);omega

private theorem single {m i j : Nat} {s : Mark} (l : size m s≤1)
    (a : i<m) (b : j<m) (x : s i=true) (y : s j=true) : i=j := by
  by_cases eq : i=j
  · exact eq
  · have yes : Erase s i j=true := by simp [Erase,sameN,andB,notB,eq,y]
    have p := nonempty b yes
    have q := erase_size a x
    omega

theorem pairs_law : PairsLaw := by
  intro t k m d f r ok
  constructor
  · intro checks i j hi hj must
    have need := (forced_law _ _ _ _ _ _ _ ok hi hj).mp must
    obtain ⟨on,_,off'⟩ := side_law _ _ _ _ _ _ _ ok hi hj need
    let s := fun x => sameN x j
    have group : Group m f s := by
      intro x _ marked
      have h : x=j := of_decide_eq_true marked
      subst x;exact off'
    have required : Required t k m d f i s :=
      fun u ord out => ⟨j,hj,by simp [s,eqB,sameN,lit],must u ord out⟩
    obtain ⟨x,_,member,time⟩ := checks i hi on s group (unit_size _ _) required
    have e : x=j := of_decide_eq_true member
    subst x;exact time
  · intro pairs i hi _ s _ l req
    obtain ⟨v,ord,out⟩ := (reach_law _ _ _ _ _).mp ok
    obtain ⟨j,hj,has,_⟩ := req _ ord out
    refine ⟨j,hj,has,pairs i j hi hj ?_⟩
    intro u legal done
    obtain ⟨x,hx,mem,time⟩ := req _ legal done
    have e := single l hj hx has mem
    subst x;exact time

theorem bridge_law : BridgeLaw := by
  intro t k m d f ok
  exact ⟨fun a r ord => Iff.trans (a r ord) (pairs_law _ _ _ _ _ r ok),
    fun a r ord => Iff.trans (a r ord) (Iff.symm (pairs_law _ _ _ _ _ r ok))⟩

end BeforeGroups
