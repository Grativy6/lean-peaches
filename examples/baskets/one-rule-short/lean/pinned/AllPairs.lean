import DecisionTime

/-! When does a list of compulsory precedences describe every legal order? -/
namespace AllPairs
open RunNames LineItems EveryQuote DecisionTime

def lower (x y : Nat) := decide (x < y)

def Earlier : View → Nat → Mark :=
fun v i j => orB (lower (v j) (v i)) (andB (sameN (v j) (v i)) (lower j i))

def Rank : Nat → View → View :=
fun m v i => size m (Earlier v i)

def Key : Mark → Nat → Mark → View :=
fun f i s j => choose (sameN j i) one
  (choose (f j) three (choose (s j) zero two))

def Probe : Nat → Mark → Nat → Mark → View :=
fun m f i s => Rank m (Key f i s)

def Still : Mark → Mark → Mark :=
fun f s j => orB (f j) (notB (s j))

def Except : Nat → Mark :=
fun j i => notB (sameN j i)

def Need : Nat → Nat → Nat → Menu → Mark → Nat → Mark :=
fun t k m d f i j => andB (f i)
  (notB (Lock t k m d (Still f (Except j)) i))

def Must : Nat → Nat → Nat → Menu → Mark → Nat → Nat → Prop :=
fun t k m d f i j => allMap (fun r =>
  implies (Order m r) (implies (Ends t k m d r f) (ltN (r j) (r i))))

def PassesPairs : Nat → Nat → Nat → Menu → Mark → View → Prop :=
fun t k m d f r => allN (fun i => allN (fun j =>
  implies (ltN i m) (implies (ltN j m)
    (implies (Must t k m d f i j) (ltN (r j) (r i))))))

def TrustPairs : Nat → Nat → Nat → Menu → Mark → Prop :=
fun t k m d f => allMap (fun r => implies (Order m r)
  (iffP (Ends t k m d r f) (PassesPairs t k m d f r)))

def Common : Nat → Nat → Nat → Menu → Mark → Nat → Prop :=
fun t k m d f i => someRead (fun a => both (Alone t k m d f i a)
  (allN (fun j => implies (ltN j m) (implies (neN i j)
    (implies (Accept t d j a) (eachMark (fun v =>
      implies (Alone t k m d f i v) (Accept t d j v))))))))

def Ready : Nat → Nat → Nat → Menu → Mark → Nat → Bool :=
fun t k m d f i => Lock t k m d (Still f (Need t k m d f i)) i

def SafeSize : Nat → Nat → Nat → Prop :=
fun t k m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f) (TrustPairs t k m d f)))

def Pad : Nat → Menu :=
fun k i x => andB (notB (sameN i zero))
  (sameN x (least k (minus i one)))

def OrderLaw : Prop :=
allN (fun m => allMap (fun v =>
  Order m (Rank m v)))

def ProbeLaw : Prop :=
allN (fun m => eachMark (fun f => allN (fun i => eachMark (fun s => allN (fun j =>
  implies (ltN i m) (implies (ltN j m) (implies (neN i j)
   (iffP (ltN (Probe m f i s j) (Probe m f i s i))
     (both (eqB (f j) off) (eqB (s j) lit))))))))))

def AccessLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => eachMark (fun s =>
  implies (FinalOnly t k m d f) (implies (ltN i m)
    (iffP (Ends t k m d (Probe m f i s) f)
      (implies (eqB (f i) lit) (eqB (Lock t k m d (Still f s) i) lit)))))))))))

def SideLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
  (implies (eqB (Need t k m d f i j) lit)
    (both (eqB (f i) lit) (both (neN i j) (eqB (f j) off)))))))))))))

def AvoidLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
    (implies (eqB (Need t k m d f i j) off)
      (both (Ends t k m d (Probe m f i (Except j)) f)
        (leN (Probe m f i (Except j) i) (Probe m f i (Except j) j)))))))))))))

def ForcedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
    (iffP (Must t k m d f i j) (eqB (Need t k m d f i j) lit)))))))))))

def IntersectionLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i => allN (fun j =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (ltN j m)
    (iffP (Must t k m d f i j)
      (both (eqB (f i) lit) (both (neN i j)
        (eachMark (fun a => implies (Alone t k m d f i a) (Accept t d j a)))))))))))))))

def EarliestLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i =>
  implies (FinalOnly t k m d f) (implies (ltN i m)
    (PassesPairs t k m d f (Probe m f i (Need t k m d f i))))))))))

def ExposeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun i =>
  implies (FinalOnly t k m d f) (implies (ltN i m) (implies (eqB (f i) lit)
    (implies (eqB (Ready t k m d f i) off)
      (deny (Ends t k m d (Probe m f i (Need t k m d f i)) f)))))))))))

def TestLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f)
    (iffP (TrustPairs t k m d f)
      (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit) (eqB (Ready t k m d f i) lit))))))))))

def CommonLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (FinalOnly t k m d f)
    (iffP (TrustPairs t k m d f)
      (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit) (Common t k m d f i))))))))))

def SafeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m =>
  implies (either (eqN k zero) (either (leN t k) (leN m (successor k))))
   (SafeSize t k m))))

def LimitLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m =>
  implies (ltN zero k) (implies (ltN k t) (implies (ltN (successor k) m)
   (both (FinalOnly t k m (Pad k) FirstOnly)
     (both (allN (fun i => allN (fun j => implies (ltN i m) (implies (ltN j m)
        (deny (Must t k m (Pad k) FirstOnly i j))))))
       (deny (TrustPairs t k m (Pad k) FirstOnly)))))))))

def ThresholdLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m =>
  iffP (SafeSize t k m)
   (either (eqN k zero) (either (leN t k) (leN m (successor k)))))))

def ThreeLaw : Prop :=
both (SafeSize two one two) (deny (SafeSize two one three))

private theorem upper (s : Mark) (n : Nat) : size n s≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [size];split <;> omega

private theorem mono {n : Nat} {s u : Mark}
    (incl : ∀x,x<n → s x=true → u x=true) : size n s≤size n u := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have old := ih fun i hi => incl i (Nat.lt_succ_of_lt hi)
    have end' := incl n (Nat.lt_succ_self _)
    rw [size,size]
    cases v : s n <;> cases z : u n <;> simp [v,z] at end' ⊢ <;> omega

private theorem strict {n j : Nat} {s u : Mark}
    (incl : ∀x,x<n → s x=true → u x=true) (l : j<n)
    (a : s j=false) (b : u j=true) : size n s<size n u := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : ∀i,i<n → s i=true → u i=true := fun i z => incl _ (Nat.lt_succ_of_lt z)
    rw [size,size]
    by_cases e : j=n
    · subst j;rw [a,b];have := mono h; simp;omega
    · have old := ih h (by omega)
      have p := incl n (Nat.lt_succ_self _)
      cases v : s n <;> cases z : u n <;> simp [v,z] at p ⊢ <;> omega

private theorem lex (v : View) (i j : Nat) :
    Earlier v i j=true ↔ (v j<v i ∨ (v j=v i ∧ j<i)) := by
  simp [Earlier,orB,lower,andB,sameN]

private theorem prior {m i j : Nat} {v : View} (l : j<m)
    (key : v j<v i ∨ (v j=v i ∧ j<i)) : Rank m v j<Rank m v i := by
  have sub : ∀x,x<m → Earlier v j x=true → Earlier v i x=true := by
    intro x _ h
    rw [lex] at h ⊢;omega
  apply strict sub l _ ((lex _ _ _).mpr key)
  simp [Earlier,lower,orB,andB,sameN]

theorem order_law : OrderLaw := by
  intro m v
  constructor
  · intro i hi
    let all : Mark := fun _ => true
    have tot := upper all m
    have x := strict (n:=m) (s:=Earlier v i) (u:=all) (fun _ _ _ => rfl) hi
      (by simp [Earlier,lower,orB,andB,sameN]) rfl
    exact Nat.lt_of_lt_of_le x tot
  · intro i j hi hj e
    change Rank m v i=Rank m v j at e
    change i=j
    by_cases x : v i<v j ∨ v i=v j ∧ i<j
    · exact False.elim (Nat.ne_of_lt (prior hi x) e)
    · by_cases y : v j<v i ∨ v j=v i ∧ j<i
      · exact False.elim (Nat.ne_of_lt (prior hj y) e.symm)
      · omega

private theorem first (m : Nat) (f : Mark) (i : Nat) (s : Mark) :
    Order m (Probe m f i s) := order_law m _

private theorem key_first (f : Mark) (i : Nat) (s : Mark) : Key f i s i=1 := by
  simp [Key,choose,sameN,one]

private theorem last {i j : Nat} {f s : Mark} (ne : i≠j) :
    Key f i s j=(if f j then 3 else if s j then 0 else 2) := by
  simp [Key,choose,sameN,Ne.symm ne,zero,two,three]

theorem probe_law : ProbeLaw := by
  intro m f i s j hi hj ne
  change Probe m f i s j<Probe m f i s i ↔ f j=false ∧ s j=true
  have x : Key f i s i=1 := key_first _ _ _
  have y : Key f i s j=_ := last ne
  constructor
  · intro l
    by_cases ok : f j=false ∧ s j=true
    · exact ok
    · have lt : Key f i s i<Key f i s j := by
        rw [x,y]
        cases v : f j <;> cases a : s j <;> simp [v,a] at ok ⊢
      exact False.elim (Nat.lt_asymm l (prior hi (Or.inl lt)))
  · rintro ⟨no,yes⟩
    apply prior hj
    left;rw [x,y,no,yes];decide

private theorem behind {m i j x : Nat} {f s : Mark} (lx : x<m) (other : i≠j)
    (yes : f j=true) (no : f x=false) : Probe m f i s x < Probe m f i s j := by
  apply prior lx
  left
  rw [last other,yes];simp only [↓reduceIte]
  by_cases e : i=x
  · subst x;rw [key_first];decide
  · rw [last e,no];cases s x <;> decide

private theorem still_off (f s : Mark) (j : Nat) :
    Still f s j=false ↔ f j=false ∧ s j=true := by
  simp [Still,notB,orB]

private theorem safe {t k m : Nat} {d : Menu} {s f : Mark} {i : Nat}
    (why : Lock t k m d (Still f s) i=true) :
    ∃a,Alone t k m d f i a ∧
       ∀j,j<m → i≠j → Accept t d j a → s j=true := by
  obtain ⟨a,l,u,only⟩ := (lock_law _ _ _ _ _ _).mp why
  have drop := fun j hj ne p => (still_off _ _ _).mp (only j hj ne p)
  exact ⟨a,⟨l,u,fun j hj ne p => (drop j hj ne p).1⟩,fun j hj ne p => (drop j hj ne p).2⟩

theorem access_law : AccessLaw := by
  intro t k m d f i s ok hi
  have order := first m f i s
  constructor
  · intro end' kept
    obtain ⟨a,⟨l,u,_⟩,prior'⟩ := ((receipt_law _ _ _ _ _ _ order).mp end').2 i hi kept
    apply (lock_law _ _ _ _ _ _).mpr
    exact ⟨a,l,u,fun j hj ne p => (still_off _ _ _).mpr
      ((probe_law m f i s j hi hj ne).mp (prior' j hj ne p))⟩
  · intro early
    apply (receipt_law _ _ _ _ _ _ order).mpr
    refine ⟨ok.1,?_⟩
    intro j hj kept
    by_cases e : i=j
    · subst j
      obtain ⟨a,alone,go⟩ := safe (early kept)
      exact ⟨a,alone,fun x hx ne p => (probe_law m f i s x hi hx ne).mpr
        ⟨alone.2.2 x hx ne p,go x hx ne p⟩⟩
    · obtain ⟨a,alone⟩ := ok.2 j hj kept
      exact ⟨a,alone,fun x hx ne p => behind hx e kept (alone.2.2 x hx ne p)⟩

private theorem except_ok {t k m i j : Nat} {d : Menu} {f : Mark} {a : Mark}
    (good : Alone t k m d f i a) (avoid : i≠j → ¬Accept t d j a) :
    Lock t k m d (Still f (Except j)) i=true := by
  apply (lock_law _ _ _ _ _ _).mpr
  refine ⟨a,good.1,good.2.1,?_⟩
  intro x hx ne p
  have diff : j≠x := by rintro rfl;exact avoid ne p
  exact (still_off _ _ _).mpr ⟨good.2.2 _ hx ne p,by simp [Except,sameN,notB,diff]⟩

private theorem unpack {t k m i j : Nat} {d : Menu} {f : Mark}
    (e : Need t k m d f i j=true) :
    f i=true ∧ Lock t k m d (Still f (Except j)) i=false := by
  simpa only [Need,andB,notB,Bool.and_eq_true,Bool.not_eq_true'] using e

theorem side_law : SideLaw := by
  intro t k m d f i j ok hi hj need
  obtain ⟨on,no⟩ := unpack need
  obtain ⟨a,p⟩ := ok.2 i hi on
  have ne : i≠j := by
    intro e
    exact Bool.noConfusion (Eq.trans no.symm (except_ok p (fun x => False.elim (x e))))
  have absent : f j=false := by
    cases u : f j with
    | false => rfl
    | true =>
      have avoid : i≠j → ¬Accept t d j a :=
        fun diff yes => Bool.noConfusion (Eq.trans u.symm (p.2.2 _ hj diff yes))
      exact Bool.noConfusion (Eq.trans no.symm (except_ok p avoid))
  exact ⟨on,ne,absent⟩

theorem avoid_law : AvoidLaw := by
  intro t k m d f i j ok hi hj no
  constructor
  · apply (access_law t k m d f i (Except j) ok hi).mpr
    intro yes
    change f i=true at yes
    change Need t k m d f i j=false at no
    simpa [Need,andB,yes,notB,eqB,lit] using no
  · apply Nat.le_of_not_gt
    intro less
    have ne : i≠j := by rintro rfl;exact Nat.lt_irrefl _ less
    have x : Except j j=true := ((probe_law _ _ _ _ _ hi hj ne).mp less).2
    simp [Except,sameN,notB] at x

private theorem cannot_avoid {t k m i j : Nat} {d : Menu} {f : Mark} {a : Mark}
    (req : Need t k m d f i j=true) (good : Alone t k m d f i a) : Accept t d j a := by
  cases v : Reads t d j a with
  | true => exact (read_law _ _ _ _).mp v
  | false =>
    have z := (unpack req).2
    have x : i≠j → ¬Accept t d j a := fun _ yes =>
      Bool.noConfusion (Eq.trans v.symm ((read_law _ _ _ _).mpr yes))
    exact Bool.noConfusion (Eq.trans z.symm (except_ok good x))

theorem forced_law : ForcedLaw := by
  intro t k m d f i j ok hi hj
  constructor
  · intro must
    change Need t k m d f i j=true
    cases e : Need t k m d f i j with
    | true => rfl
    | false =>
      obtain ⟨run,inv⟩ := avoid_law _ _ _ _ _ _ _ ok hi hj e
      exact False.elim (Nat.not_le_of_lt (must _ (first _ _ _ _) run) inv)
  · intro need r order end'
    obtain ⟨held,ne,_⟩ := side_law _ _ _ _ _ _ _ ok hi hj need
    obtain ⟨a,alone,time⟩ := ((receipt_law _ _ _ _ _ _ order).mp end').2 i hi held
    exact time j hj ne (cannot_avoid need alone)

theorem intersection_law : IntersectionLaw := by
  intro t k m d f i j ok hi hj
  have cond := forced_law _ _ _ _ _ i j ok hi hj
  constructor
  · intro must
    obtain ⟨held,diff,_⟩ := side_law _ _ _ _ _ _ _ ok hi hj (cond.mp must)
    exact ⟨held,diff,fun _ a => cannot_avoid (cond.mp must) a⟩
  · rintro ⟨held,diff,same⟩
    intro r order end'
    obtain ⟨a,alone,time⟩ := ((receipt_law _ _ _ _ _ _ order).mp end').2 i hi held
    exact time j hj diff (same a alone)

theorem earliest_law : EarliestLaw := by
  intro t k m d f i ok hi
  intro u j hu hj must
  have need := (forced_law _ _ _ _ _ _ _ ok hu hj).mp must
  obtain ⟨held,ne,no⟩ := side_law _ _ _ _ _ _ _ ok hu hj need
  by_cases e : i=u
  · subst u
    exact (probe_law _ _ _ _ _ hi hj ne).mpr ⟨no,need⟩
  · exact behind hj e held no

theorem expose_law : ExposeLaw := by
  intro t k m d f i ok hi on no end'
  have yes := (access_law _ _ _ _ _ _ _ ok hi).mp end' on
  exact Bool.noConfusion (Eq.trans (Eq.symm no) yes)

theorem test_law : TestLaw := by
  intro t k m d f ok
  constructor
  · intro trust i hi kept
    have x := (trust _ (first _ _ _ _)).mpr (earliest_law _ _ _ _ _ i ok hi)
    exact (access_law _ _ _ _ _ _ _ ok hi).mp x kept
  · intro yes r order
    constructor
    · exact fun end' _ _ _ _ must => must r order end'
    · intro all
      apply (receipt_law _ _ _ _ _ _ order).mpr
      refine ⟨ok.1,?_⟩
      intro i hi kept
      obtain ⟨a,alone,go⟩ := safe (yes i hi kept)
      exact ⟨a,alone,fun j hj ne pass =>
        all i j hi hj ((forced_law _ _ _ _ _ _ _ ok hi hj).mpr (go j hj ne pass))⟩

theorem common_law : CommonLaw := by
  intro t k m d f ok
  constructor
  · intro trust i hi kept
    have y := (test_law _ _ _ _ _ ok).mp trust i hi kept
    obtain ⟨a,alone,go⟩ := safe y
    exact ⟨a,alone,fun j hj ne pass _ v => cannot_avoid (go j hj ne pass) v⟩
  · intro every
    apply (test_law _ _ _ _ _ ok).mpr
    intro i hi kept
    obtain ⟨a,alone,contains⟩ := every i hi kept
    apply (lock_law _ _ _ _ _ _).mpr
    refine ⟨a,alone.1,alone.2.1,?_⟩
    intro j hj ne pass
    have must := (intersection_law _ _ _ _ _ _ _ ok hi hj).mpr ⟨kept,ne,contains j hj ne pass⟩
    exact (still_off _ _ _).mpr ⟨alone.2.2 j hj ne pass,(forced_law _ _ _ _ _ _ _ ok hi hj).mp must⟩

private theorem any_ok (n : Nat) (p : Mark) :
    anyIndex n p=true ↔ ∃ j, j<n ∧ p j=true := by
  induction n with
  | zero => simp [anyIndex]
  | succ n ih =>
    rw [anyIndex,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,l,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,l,h⟩
      by_cases e : i=n
      · subst i;exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩


private theorem empty_size (t : Nat) : size t (fun _ => false)=0 := by
  induction t <;> simp_all [size]

private theorem add_cost (a : Mark) (x t : Nat) :
    size t (fun y => sameN y x || a y) ≤ size t a+1 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [size,size]
    by_cases e : t=x
    · subst x
      have eq : size t (fun y => sameN y t || a y) ≤ size t a := by
        apply mono
        intro y l u
        simpa [sameN,Nat.ne_of_lt l] using u
      rw [show sameN t t=true by simp [sameN]]; cases a t <;> simp <;> omega
    · rw [show sameN t x=false by simp [sameN,e]];simp;omega

private theorem separate_line {t k m i j : Nat} {d : Menu} {f : Mark}
    (on : f i=true) (hj : j<m) (ne : i≠j)
    (v : Still f (Need t k m d f i) j=true)
    (ok : FinalOnly t k m d f) (hi : i<m) :
    ∃x,x<t ∧ Support d i x=true ∧ d j x=true ∧ 0<k := by
  have no : Need t k m d f i j=false := by
    cases e : Need t k m d f i j
    · rfl
    · have gone := (side_law _ _ _ _ _ _ _ ok hi hj e).2.2
      exact Bool.noConfusion (Eq.trans v.symm ((still_off _ _ _).mpr ⟨gone,e⟩))
  have u : Lock t k m d (Still f (Except j)) i=true := by
    simpa [Need,on,andB,notB] using no
  obtain ⟨a,l,b,p⟩ := (lock_law _ _ _ _ _ _).mp u
  have bad : Reads t d j a=false := by
    cases e : Reads t d j a
    · rfl
    · have y := ((still_off _ _ _).mp (p _ hj ne ((read_law _ _ _ _).mp e))).2
      change Except j j=true at y
      simp [Except,sameN,notB] at y
  have ex : anyIndex t (fun y => a y && d j y)=true := by
    simpa [Reads,notB,andB] using bad
  obtain ⟨x,hx,yes⟩ := (any_ok _ _).mp ex
  obtain ⟨mark,miss⟩ := (Bool.and_eq_true _ _).mp yes
  have positive := strict (s:=fun _ => false) (u:=a)
    (fun _ _ h => Bool.noConfusion h) hx rfl mark
  rw [empty_size] at positive
  exact ⟨x,hx,b x hx mark,miss,Nat.lt_of_lt_of_le positive l⟩

private theorem sparse {t k m i : Nat} {d : Menu} {f : Mark}
    (ok : FinalOnly t k m d f) (hi : i<m) (on : f i=true) (n : Nat) (hn : n≤m) :
    ∃a,Accept t d i a ∧ size t a+(if i<n then 1 else 0)≤n ∧
      (k=0 → size t a=0) ∧
      ∀j,j<n → i≠j → Still f (Need t k m d f i) j=true → ¬Accept t d j a := by
  induction n with
  | zero =>
    refine ⟨fun _ => false,fun _ _ h => Bool.noConfusion h,by simp [empty_size],
      fun _ => empty_size _,?_⟩
    intro j hj;omega
  | succ n ih =>
    obtain ⟨a,good,cost,base,old⟩ := ih (by omega)
    by_cases live : i≠n ∧ Still f (Need t k m d f i) n=true
    · obtain ⟨x,hx,matchX,miss,pos⟩ := separate_line on hn live.1 live.2 ok hi
      refine ⟨fun y => sameN y x || a y,?_,?_,by omega,?_⟩
      · intro y hy used
        rcases (Bool.or_eq_true _ _).mp used with e|e
        · have eq : y=x := of_decide_eq_true e
          subst y;exact matchX
        · exact good y hy e
      · have := add_cost a x t
        have := live.1
        split at cost <;> split <;> omega
      · intro j hj ne alive pass
        by_cases e : j=n
        · subst j
          have z : Support d n x=true := pass x hx (by simp [eqB,lit,sameN])
          simp [Support,notB,miss] at z
        · exact old j (by omega) ne alive (fun y hy yes =>
            pass y hy ((Bool.or_eq_true _ _).mpr (Or.inr yes)))
    · refine ⟨a,good,by split <;> omega,base,?_⟩
      intro j hj ne alive
      by_cases e : j=n
      · subst j;exact False.elim (live ⟨ne,alive⟩)
      · exact old j (by omega) ne alive

theorem safe_law : SafeLaw := by
  intro t k m boundary d f ok
  apply (test_law _ _ _ _ _ ok).mpr
  intro i hi on
  obtain ⟨a,matchA,cost,base,beat⟩ := sparse ok hi on m (Nat.le_refl _)
  apply (lock_law _ _ _ _ _ _).mpr
  refine ⟨a,?_,matchA,?_⟩
  · have h := upper a t
    change i<m at hi
    unfold either eqN leN zero successor at boundary
    change size t a≤k
    rw [ite_eq_left hi] at cost
    omega
  · intro j hj ne p
    change Still f (Need t k m d f i) j=false
    cases e : Still f (Need t k m d f i) j with
    | false => rfl
    | true => exact False.elim (beat j hj ne e p)

private theorem pad_pass (k t : Nat) (a : Mark) : Accept t (Pad k) 0 a := by
  intro x _ _
  simp [eqB,lit,Pad,notB,andB,sameN,Support,zero]

private theorem pad_final (k t m : Nat) (hm : 0<m) : FinalOnly t k m (Pad k) FirstOnly := by
  constructor
  · exact fun a _ _ => ⟨0,hm,rfl,pad_pass _ _ _⟩
  · intro i _ yes
    have z : i=0 := of_decide_eq_true yes
    subst i
    refine ⟨fun _ => false,Nat.le_trans (Nat.le_of_eq (empty_size t)) (Nat.zero_le k),pad_pass _ _ _,?_⟩
    intro j _ ne _
    have d : j≠0 := Ne.symm ne
    simp [eqB,FirstOnly,sameN,zero,off,d]

private theorem skip_rival {k t m : Nat} (pos : 0<k) (space : k<t)
    (j : Nat) (ne : 0≠j) :
    Lock t k m (Pad k) (Still FirstOnly (Except j)) 0=true := by
  let x := min k (j-1)
  have lo : x<t := by unfold x;omega
  let a := fun y => sameN y x
  have cost : size t a≤1 := by
    have h := add_cost (fun _ => false) x t
    simpa [a,empty_size] using h
  have no : ¬Accept t (Pad k) j a := by
    intro p
    have on : a x=true := by simp [a,sameN]
    have z : Support (Pad k) j x=true := p x lo on
    have e : j≠0 := Ne.symm ne
    simp [Support,Pad,x,least,minus,one,zero,notB,sameN,andB,e] at z
  apply except_ok (a:=a) _ (fun _ => no)
  refine ⟨Nat.le_trans cost pos,pad_pass _ _ _,?_⟩
  intro i _ diff _
  have e : i≠0 := Ne.symm diff
  simp [eqB,off,FirstOnly,zero,sameN,e]

private theorem no_pairs {k t m : Nat} (pos : 0<k) (space : k<t)
    (ok : FinalOnly t k m (Pad k) FirstOnly) (i j : Nat) (hi : i<m) (hj : j<m) :
    ¬Must t k m (Pad k) FirstOnly i j := by
  intro forced
  have need := (forced_law _ _ _ _ _ _ _ ok hi hj).mp forced
  obtain ⟨yes,ne,_⟩ := side_law _ _ _ _ _ _ _ ok hi hj need
  have z : i=0 := of_decide_eq_true yes
  subst i
  exact Bool.noConfusion (Eq.trans (unpack need).2.symm (skip_rival pos space j ne))

private theorem front_size {n l : Nat} {a : Mark} (h : l≤n)
    (p : ∀x,x<l → a x=true) : l≤size n a := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    rw [size]
    by_cases u : l≤n
    · have := ih u p;omega
    · have old := ih (Nat.le_refl _) (fun x hx => p x (by omega))
      rw [p _ (by omega)];simp;omega

theorem limit_law : LimitLaw := by
  intro t k m pos space many
  change 0<k at pos
  change k<t at space
  change k+1<m at many
  have ok := pad_final k t m (by omega)
  refine ⟨ok,no_pairs pos space ok,?_⟩
  intro trust
  have identity : Order m Forward := ⟨fun _ l => l,fun _ _ _ _ e => e⟩
  have feasible : Ends t k m (Pad k) Forward FirstOnly :=
    (trust Forward identity).mpr (fun i j hi hj p => False.elim (no_pairs pos space ok i j hi hj p))
  have cert := (receipt_law _ _ _ _ _ _ identity).mp feasible
  obtain ⟨a,⟨small,_,_⟩,before⟩ := cert.2 0 (show 0<m by omega) rfl
  have every : ∀x,x<k+1 → a x=true := by
    intro x l
    have j : x+1<m := by omega
    cases u : a x with
    | true => rfl
    | false =>
      have pass : Accept t (Pad k) (x+1) a := by
        intro y _ on
        have diff : y≠x := by rintro rfl;exact Bool.noConfusion (Eq.trans u.symm on)
        simp [eqB,Support,Pad,notB,least,minus,sameN,andB,zero,one,lit,
              Nat.min_eq_right (show x≤k by omega),diff]
      exact False.elim (Nat.not_lt_zero _ (before _ j (show 0≠x+1 by omega) pass))
  exact Nat.not_lt_of_ge small (front_size space every)

theorem threshold_law : ThresholdLaw := by
  intro t k m
  refine ⟨?_,safe_law _ _ _⟩
  intro safe
  by_cases e : k=0
  · exact Or.inl e
  by_cases x : t≤k
  · exact Or.inr (Or.inl x)
  by_cases y : m≤k+1
  · exact Or.inr (Or.inr y)
  obtain ⟨ok,_,no⟩ := limit_law t k m (show 0<k by omega) (show k<t by omega) (show k+1<m by omega)
  exact False.elim (no (safe _ _ ok))

theorem three_law : ThreeLaw := by
  exact ⟨safe_law _ _ _ (Or.inr (Or.inr (Nat.le_refl 2))),
    fun safe => (limit_law _ _ _ (Nat.zero_lt_succ _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)).2.2
      (safe _ _ (pad_final _ _ _ (Nat.zero_lt_succ _)))⟩

end AllPairs
