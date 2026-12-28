import Keep

namespace QuietLine
open RunNames Retired CompleteTable Keep
def greater (u v : Nat) := max u v

def Width : Nat → Ledger → Seen → Nat :=
fun n l x => subN (upper n l x) (lower n l x)

def UnderAt : Nat → Rule → Rule → Seen → Nat → Prop :=
fun n a b s r => allSeen (fun x => allSeen (fun y => implies (Part n x s)
  (implies (Part n y s) (leN (addN (a x) (b y)) (addN (count n s) r)))))

def Under : Nat → Rule → Rule → Nat → Prop :=
fun n a b r => allSeen (fun s => UnderAt n a b s r)

def Across : Nat → Rule → Rule → Nat → Prop :=
fun n a c r => Under n a (Other n c) r

def AnyAt : Nat → Ledger → Ledger → Seen → Nat → Prop :=
fun n l m s r => allRule (fun a => allRule (fun c =>
  implies (Completion n l a) (implies (Completion n m c)
    (UnderAt n a (Other n c) s r))))

def Compatible : Nat → Ledger → Ledger → Nat → Nat → Prop :=
fun n l m p q => someRule (fun a => someRule (fun c =>
  both (Completion n l a) (both (Completion n m c)
    (both (Across n a c p) (Across n c a q)))))

def CrossRows : Nat → Ledger → Ledger → Nat → Prop :=
fun n l m p => allSeen (fun x => allN (fun u => allSeen (fun y => allN (fun v =>
  implies (has l x u) (implies (has m y v) (leN u (addN (addN v (gap n x y)) p)))))))

def Closest : Nat → Ledger → Ledger → Rule :=
fun n l m x => greater (lower n l x) (least (upper n l x) (lower n m x))

def InterimA : Nat → Ledger → Nat → Rule :=
fun n l p x => least (upper n l x) (addN (lower n l x) p)

def InterimB : Nat → Ledger → Nat → Nat → Rule :=
fun n l p q x => least (Other n (InterimA n l p) x) (addN (Other n (upper n l) x) q)

def Buffered : Nat → Ledger → Rule → Rule → Nat → Nat → Prop :=
fun n l a b p q => both (both (Up n a) (Up n b)) (both (Safe n a b)
  (allRule (fun c => implies (Completion n l c)
    (both (Under n a (Other n c) p) (Under n c b q)))))

def Respects : Nat → Ledger → Rule → Rule → Prop :=
fun n l a b => allSeen (fun x => allN (fun u => implies (has l x u)
  (both (eqN (a x) u) (eqN (addN u (b x)) (count n x)))))

def CanPause : Nat → Ledger → Nat → Nat → Nat → Prop :=
fun n l p q w => someRule (fun a => someRule (fun b =>
  both (Buffered n l a b p q) (both (Respects n l a b)
    (allSeen (fun x => leN (count n x) (addN (addN (a x) (b x)) w))))))

def PeakLaw : Prop :=
allN (fun n => allLedger (fun l => allLedger (fun m => implies (Extends n l)
  (implies (Extends n m) (allSeen (fun x => allN (fun p =>
    iffP (AnyAt n l m x p) (leN (upper n l x) (addN (lower n m x) p)))))))))

def AgreementLaw : Prop :=
allN (fun n => allLedger (fun l => allLedger (fun m =>
  implies (Extends n l) (implies (Extends n m)
    (allN (fun p => allN (fun q => iffP (Compatible n l m p q)
      (both (CrossRows n l m p) (CrossRows n m l q)))))))))

def MergeLaw : Prop :=
allN (fun n => allLedger (fun l => allLedger (fun m =>
  implies (Extends n l) (implies (Extends n m)
    (iffP (Compatible n l m zero zero)
      (someRule (fun a => both (Completion n l a) (Completion n m a))))))))

def WidthLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun x => allN (fun p => iffP (AnyAt n l l x p) (leN (Width n l x) p))))))

def BuildLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => both (Buffered n l (InterimA n l p) (InterimB n l p q) p q)
    (Respects n l (InterimA n l p) (InterimB n l p q)))))))

def HoldLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => allSeen (fun s =>
    eqN (addN (addN (InterimA n l p s) (InterimB n l p q s))
       (subN (Width n l s) (addN p q))) (count n s)))))))

def TradeLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => allN (fun w => iffP (CanPause n l p q w)
    (allSeen (fun x => leN (Width n l x) (addN (addN p q) w)))))))))

def FullLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun r => iffP (CanPause n l r r zero)
    (allSeen (fun x => leN (Width n l x) (double r)))))))

def KeepLaw : Prop :=
allN (fun n => allLedger (fun l => allRule (fun a => implies (Completion n l a)
  (iffP (KeepAll n l a) (CanPause n l zero zero zero)))))

def TrustLaw : Prop :=
allN (fun n => allLedger (fun l => allRule (fun a => implies (Completion n l a)
  (iffP (KeepAll n l a) (allSeen (fun s => AnyAt n l l s zero))))))

theorem whole {n : Nat} {l : Ledger} (e : Extends n l) :
    Completion n l (lower n l) ∧ Completion n l (upper n l) :=
  envelope_law n l ((CompleteTable.exact_law n l).mp e)

theorem facts {n : Nat} {l : Ledger} {a : Rule} (c : Completion n l a) :
    Up n a ∧ Up n (Other n a) ∧ ∀ x, a x ≤ count n x := by
  obtain ⟨b,r⟩ := c.2
  obtain ⟨aUp,bUp⟩ := (valid_law n a b r.1).mp r.2
  refine ⟨aUp,?_,?_⟩
  · intro x y part
    have bx : b x = Other n a x := other_law n _ _ r x
    have by' : b y = Other n a y := other_law n _ _ r y
    rw [←bx,←by']
    exact bUp _ _ part
  · intro x
    have sum : a x + b x = count n x := r.1 x
    omega

theorem squeeze {n : Nat} {l : Ledger} {a : Rule} (c : Completion n l a) (x : Seen) :
    lower n l x ≤ a x ∧ a x ≤ upper n l x := by
  have d := ((rule_law _ _).mp c.2).2
  obtain ⟨lo,hi⟩ := fence_law n l x (a x)
  constructor
  · apply lo.mpr
    intro y v row
    rw [←show a y = v from c.1 _ _ row]
    exact d y x
  · apply hi.mpr
    refine ⟨(facts c).2.2 x,?_⟩
    intro y v row
    rw [←show a y = v from c.1 _ _ row]
    exact d x y

theorem crossed {n : Nat} {l m : Ledger} {a b : Rule}
    (c : Completion n l a) (d : Completion n m b) (s : Seen) (p : Nat) :
    UnderAt n a (Other n b) s p ↔ a s ≤ b s + p := by
  have h := (facts d).2.2 s
  constructor
  · intro ok
    have z : a s + (count n s - b s) ≤ count n s + p :=
      ok s s (fun _ _ hit => hit) (fun _ _ hit => hit)
    omega
  · intro z x y hx hy
    have i : a x ≤ a s := (facts c).1 x s hx
    have j : count n y - b y ≤ count n s - b s := (facts d).2.1 y s hy
    change a x + (count n y - b y) ≤ count n s + p
    omega

theorem peak_law : PeakLaw := by
  intro n l m okL okM s p
  constructor
  · intro h
    have a := (whole okL).2
    have b := (whole okM).1
    exact (crossed a b s p).mp (h _ _ a b)
  · intro h a b c d
    exact (crossed c d s p).mpr (Nat.le_trans (squeeze c s).2
      (Nat.le_trans h (Nat.add_le_add_right (squeeze d s).1 p)))

theorem closestFits {n : Nat} {l m : Ledger} (x : Extends n l) (y : Extends n m) :
    Completion n l (Closest n l m) := by
  obtain ⟨a,b⟩ := whole x
  have c := (whole y).1
  refine ⟨?_,(rule_law n _).mpr ?_⟩
  · intro u v h
    have ha : lower n l u = v := a.1 u v h
    have hb : upper n l u = v := b.1 u v h
    unfold Closest greater least eqN
    omega
  · obtain ⟨za,da⟩ := (rule_law n _).mp a.2
    obtain ⟨zb,db⟩ := (rule_law n _).mp b.2
    obtain ⟨zc,dc⟩ := (rule_law n _).mp c.2
    constructor
    · unfold eqN at za zb zc
      simp [eqN,Closest,greater,least,za,zb,zc]
    · intro i j
      have aa : lower n l i ≤ lower n l j + gap n i j := da i j
      have bb : upper n l i ≤ upper n l j + gap n i j := db i j
      have cc : lower n m i ≤ lower n m j + gap n i j := dc i j
      unfold leN Closest greater least addN
      omega

theorem localDistance {n : Nat} {l m : Ledger} (ok : Extends n l)
    {p : Nat} (rows : CrossRows n l m p) (s : Seen) :
    lower n l s ≤ upper n m s + p := by
  have a := (whole ok).1
  suffices (lower n l s - p ≤ upper n m s) by omega
  apply (fence_law n m _ _).2.mpr
  constructor
  · exact Nat.le_trans (Nat.sub_le _ _) ((facts a).2.2 s)
  · intro y v mem
    have h : lower n l s ≤ v + gap n s y + p := by
      apply (fence_law _ _ _ _).1.mpr
      intro x u k
      have r : u ≤ v + gap n x y + p := rows _ _ _ _ k mem
      have t : gap n x y ≤ gap n x s + gap n s y := triangle_law n x s y
      unfold leN addN
      omega
    unfold leN addN
    omega

theorem witnessRows {n p : Nat} {l m : Ledger} {a b : Rule}
    (x : Completion n l a) (y : Completion n m b) (c : Across n a b p) :
    CrossRows n l m p := by
  intro i u j v hi hj
  have r : a i ≤ b i + p := (crossed x y i p).mp (c i)
  have d : b i ≤ b j + gap n i j := ((rule_law n _).mp y.2).2 i j
  have e : a i = u := x.1 _ _ hi
  have f : b j = v := y.1 _ _ hj
  unfold leN addN
  omega

theorem chosen {n p : Nat} {l m : Ledger} (x : Extends n l) (y : Extends n m)
    (z : CrossRows n l m p) :
    Across n (Closest n l m) (Closest n m l) p := by
  intro s
  apply (crossed (closestFits x y) (closestFits y x) s p).mpr
  have d := localDistance x z s
  unfold Closest greater least
  omega

theorem agreement_law : AgreementLaw := by
  intro n l m a b p q
  constructor
  · rintro ⟨_,_,x,y,i,j⟩
    exact ⟨witnessRows x y i,witnessRows y x j⟩
  · rintro ⟨x,y⟩
    exact ⟨_,_,closestFits a b,closestFits b a,chosen a b x,chosen b a y⟩

theorem merge_law : MergeLaw := by
  intro n l m _ _
  constructor
  · rintro ⟨a,b,x,y,i,j⟩
    refine ⟨a,x,?_,x.2⟩
    intro s u h
    have t : b s = u := y.1 _ _ h
    have v : a s ≤ b s + 0 := (crossed x y s 0).mp (i s)
    have w : b s ≤ a s + 0 := (crossed y x s 0).mp (j s)
    unfold eqN
    omega
  · rintro ⟨a,x,y⟩
    exact ⟨a,a,x,y,fun s => (crossed x y s 0).mpr (Nat.le_refl _),
      fun s => (crossed y x s 0).mpr (Nat.le_refl _)⟩

theorem width_law : WidthLaw := by
  intro n l e x p
  change AnyAt n l l x p ↔ upper n l x - lower n l x ≤ p
  exact (peak_law n l l e e x p).trans (by unfold leN addN; omega)
theorem restrictions {n p q : Nat} {l : Ledger} {a b : Rule}
    (ok : Extends n l) (r : Buffered n l a b p q) (s : Seen) :
    a s ≤ lower n l s + p ∧ b s ≤ (count n s - upper n l s) + q := by
  obtain ⟨lo,hi⟩ := whole ok
  have ls := (facts lo).2.2 s
  have us := (facts hi).2.2 s
  have seen : Part n s s := fun _ _ t => t
  have u : a s + (count n s - lower n l s) ≤ count n s + p :=
    (r.2.2 _ lo).1 s s s seen seen
  have v : upper n l s + b s ≤ count n s + q :=
    (r.2.2 _ hi).2 s s s seen seen
  omega

theorem build_law : BuildLaw := by
  intro n l ok p q
  obtain ⟨lo,hi⟩ := whole ok
  obtain ⟨la,lb,lc⟩ := facts lo
  obtain ⟨ua,ub,uc⟩ := facts hi
  have upA : Up n (InterimA n l p) := by
    intro x y h
    have ux : upper n l x ≤ upper n l y := ua x y h
    have lx : lower n l x ≤ lower n l y := la x y h
    simp only [leN, InterimA, least, addN]
    omega
  have upB : Up n (InterimB n l p q) := by
    intro x y h
    have w : count n x - lower n l x ≤ count n y - lower n l y := lb x y h
    have z : count n x - upper n l x ≤ count n y - upper n l y := ub x y h
    unfold leN InterimB Other subN InterimA least addN
    omega
  refine ⟨⟨⟨upA,upB⟩,?_,?_⟩,?_⟩
  · intro s x y hx hy
    have u := upA x s hx
    have v := upB y s hy
    have k := uc s
    unfold leN at u v
    refine Nat.le_trans (Nat.add_le_add u v) ?_
    simp only [InterimB, Other, InterimA, subN, least, addN]
    omega
  · intro c h
    have h' := facts h
    constructor
    · intro s x y hx hy
      have u : InterimA n l p x ≤ InterimA n l p s := upA x s hx
      have v : Other n c y ≤ Other n c s := h'.2.1 y s hy
      refine Nat.le_trans (Nat.add_le_add u v) ?_
      have k := (squeeze h s).1
      have m := h'.2.2 s
      unfold InterimA least addN Other subN
      omega
    · intro s x y hx hy
      have u : c x ≤ c s := h'.1 x s hx
      have v : InterimB n l p q y ≤ InterimB n l p q s := upB y s hy
      refine Nat.le_trans (Nat.add_le_add u v) ?_
      have k := (squeeze h s).2
      have m := uc s
      unfold InterimB least addN Other subN
      omega
  · intro s v mem
    have i : lower n l s = v := lo.1 _ _ mem
    have j : upper n l s = v := hi.1 _ _ mem
    have k := uc s
    simp only [both, eqN, InterimB, Other, InterimA, addN, subN, least]
    omega

theorem hold_law : HoldLaw := by
  intro n l ok p q s
  have h := (facts (whole ok).2).2.2 s
  have t := (squeeze (whole ok).1 s).2
  simp only [eqN, Width, InterimB, Other, InterimA, subN, least, addN]
  omega

theorem trade_law : TradeLaw := by
  intro n l ok p q w
  constructor
  · rintro ⟨a,b,r,_,use⟩ s
    obtain ⟨u,v⟩ := restrictions ok r s
    have t : count n s ≤ a s + b s + w := use s
    have h := (facts (whole ok).2).2.2 s
    unfold leN Width subN addN
    omega
  · intro test
    obtain ⟨h,keep⟩ := build_law n l ok p q
    refine ⟨_,_,h,keep,?_⟩
    intro s
    have i := hold_law n l ok p q s
    have k : Width n l s ≤ p + q + w := test s
    unfold eqN addN subN at i
    unfold leN addN
    omega

theorem full_law : FullLaw := fun n l ok r => trade_law n l ok r r 0

theorem trust_law : TrustLaw := by
  intro n l a c
  have ok : Extends n l := ⟨_,c⟩
  refine (Keep.exact_law n l a c).symm.trans ?_
  constructor
  · intro unique s
    apply (peak_law n l l ok ok s 0).mpr
    have u : a s = lower n l s := unique _ (whole ok).1 s
    have v : a s = upper n l s := unique _ (whole ok).2 s
    unfold leN addN
    omega
  · intro all g h s
    have bound : upper n l s ≤ lower n l s + 0 := (peak_law n l l ok ok s 0).mp (all s)
    have f := squeeze c s
    have v := squeeze h s
    unfold eqN
    omega

theorem keep_law : KeepLaw := by
  intro n l a c
  have ok : Extends n l := ⟨_,c⟩
  refine (trust_law n l a c).trans (Iff.trans ?_ (trade_law n l ok 0 0 0).symm)
  exact ⟨fun all s => (width_law n l ok s 0).mp (all s),
         fun all s => (width_law n l ok s 0).mpr (all s)⟩

end QuietLine
