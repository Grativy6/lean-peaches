import LineItems

/-! Two more reviewers. The parameter n counts old bins, indexed from zero. -/
namespace TwoMore
open RunNames LineItems

def accMass (a : View) : Nat → Nat
  | 0 => 0
  | i+1 => accMass a i + a i

def subN (x y : Nat) := x - y

def takeEdge (r : View) : View
  | 0 => 0
  | i+1 => min (r i - takeEdge r i) (r (i+1))

def Pad : Nat → View → View :=
fun n a i => choose (sameN i n) zero (a i)

def Old : Nat → View → View :=
fun n a => accMass (Pad n a)

def Ledger : Nat → View → View → View → View → View → Prop :=
fun n a b s t f => both (eqN (f zero) zero)
  (both (allN (fun i => implies (leN i n)
    (eqN (Pad n a i) (addN (addN (s i) (t i)) (f (successor i))))))
  (both (eqN (b zero) (s zero))
  (both (allN (fun i => implies (ltN i n)
    (eqN (b (successor i)) (addN (addN (s (successor i)) (t i)) (f i)))))
    (eqN (b (successor n)) (f n)))))

def Flows : Nat → View → View → View → Prop :=
fun n a b f => someMap (fun s => someMap (fun t => Ledger n a b s t f))

def Total : Nat → View → View → Prop :=
fun n a b => eqN (Old n a (successor n)) (accMass b (successor (successor n)))

def Fits : Nat → View → View → Prop :=
fun n a b => both (Total n a b)
  (allN (fun i => implies (leN i n) (both
    (leN (accMass b (successor i)) (Old n a (successor i)))
    (leN (Old n a i) (accMass b (successor (successor i)))))))

def LocalCuts : Nat → View → View → View → Prop :=
fun n a b f => both (Total n a b) (both (eqN (f zero) zero)
  (allN (fun i => implies (leN i n) (both
    (leN (Old n a i) (addN (accMass b (successor i)) (f i)))
    (leN (addN (addN (accMass b (successor i)) (f i)) (f (successor i)))
      (Old n a (successor i)))))))

def Stays : Nat → View → View → View → View :=
fun n a b f i => subN (addN (accMass b (successor i)) (f i)) (Old n a i)

def Singles : Nat → View → View → View → View :=
fun n a b f i => subN (Old n a (successor i))
  (addN (addN (accMass b (successor i)) (f i)) (f (successor i)))

def Base : Nat → View → View → View :=
fun n a b i => subN (Old n a i) (accMass b (successor i))

def Room : Nat → View → View → View :=
fun n a b => Singles n a b (Base n a b)

def Trade : Nat → View → View → Prop :=
fun n r z => both (eqN (z zero) zero) (allN (fun i => implies (leN i n)
  (leN (addN (z i) (z (successor i))) (r i))))

def Lift : Nat → View → View → View → View :=
fun n a b z i => addN (Base n a b i) (z i)

def Extra : Nat → View → View → View → View :=
fun n a b f i => subN (f i) (Base n a b i)

def Amount : Nat → View → Nat :=
fun n f => accMass f (successor n)

def Limit : Nat → View → Nat :=
fun n r => Amount n (takeEdge r)

def Clipped : View → Nat → View :=
fun r k i => subN (least k (Amount i (takeEdge r))) (least k (accMass (takeEdge r) i))

def Price : Nat → View → View → Prop :=
fun n r c => both (allN (fun i => implies (leN i n)
  (either (eqN (c i) zero) (eqN (c i) (r i)))))
  (allN (fun i => implies (ltN i n)
    (either (eqN (c i) (r i)) (eqN (c (successor i)) (r (successor i))))))

def Low : Nat → View → View → Nat :=
fun n a b => Amount n (Base n a b)

def High : Nat → View → View → Nat :=
fun n a b => addN (Low n a b) (Limit n (Room n a b))

def Occurs : Nat → View → View → Nat → Prop :=
fun n a b k => someMap (fun f => both (Flows n a b f) (eqN (Amount n f) k))

def Apart : Nat → View → Prop :=
fun n r => allN (fun i => implies (ltN i n)
  (either (eqN (r i) zero) (eqN (r (successor i)) zero)))

def UniqueLedger : Nat → View → View → Prop :=
fun n a b => allMap (fun s => allMap (fun t => allMap (fun f =>
  allMap (fun u => allMap (fun v => allMap (fun g =>
  implies (Ledger n a b s t f) (implies (Ledger n a b u v g)
    (allN (fun i => implies (leN i n)
      (both (eqN (s i) (u i)) (both (eqN (t i) (v i)) (eqN (f i) (g i)))))))))))))

def Plan : Nat → View → View → Nat → View :=
fun n a b k => Lift n a b (Clipped (Room n a b) (subN k (Low n a b)))

def Pulse : Nat → Nat → View :=
fun i k j => choose (sameN j (successor i)) k zero

def BalanceLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun t => allMap (fun f => allN (fun i =>
  implies (Ledger n a b s t f) (implies (leN i n)
    (both (eqN (addN (accMass b (successor i)) (f i)) (addN (Old n a i) (s i)))
      (eqN (Old n a (successor i))
        (addN (addN (addN (accMass b (successor i)) (f i)) (f (successor i))) (t i))))))))))))

def RecoverLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun t => allMap (fun f => allN (fun i =>
  implies (Ledger n a b s t f) (implies (leN i n)
    (both (eqN (s i) (Stays n a b f i)) (eqN (t i) (Singles n a b f i)))))))))))

def CutsLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun f =>
  iffP (Flows n a b f) (LocalCuts n a b f)))))

def BaselineLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  iffP (Fits n a b) (Ledger n a b (Stays n a b (Base n a b)) (Room n a b) (Base n a b)))))

def ReportsLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  iffP (someMap (fun f => Flows n a b f)) (Fits n a b))))

def LiftLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun z =>
  iffP (Flows n a b (Lift n a b z)) (both (Fits n a b) (Trade n (Room n a b) z))))))

def AllLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun f =>
  implies (Flows n a b f) (both (Trade n (Room n a b) (Extra n a b f))
    (allN (fun i => implies (leN i n) (eqN (f i) (Lift n a b (Extra n a b f) i)))))))))

def GreedyLaw : Prop :=
allN (fun n => allMap (fun r =>
  Trade n r (takeEdge r)))

def CeilingLaw : Prop :=
allN (fun n => allMap (fun r => allMap (fun z => allMap (fun c =>
  implies (Trade n r z) (implies (Price n r c) (leN (Amount n z) (Amount n c)))))))

def CoverLaw : Prop :=
allN (fun n => allMap (fun r =>
  someMap (fun c => both (Price n r c) (eqN (Amount n c) (Limit n r)))))

def ClipLaw : Prop :=
allN (fun n => allMap (fun r => allN (fun k =>
  both (Trade n r (Clipped r k)) (eqN (Amount n (Clipped r k)) (least k (Limit n r))))))

def RangeLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun k =>
  iffP (Occurs n a b k) (both (Fits n a b)
    (both (leN (Low n a b) k) (leN k (High n a b))))))))

def GapLaw : Prop :=
allN (fun n => allMap (fun r =>
  iffP (eqN (Limit n r) zero) (Apart n r)))

def UniqueLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  implies (Fits n a b) (iffP (UniqueLedger n a b) (Apart n (Room n a b))))))

def CountLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  implies (Fits n a b) (iffP (UniqueLedger n a b) (eqN (Low n a b) (High n a b))))))

def PlanLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun k =>
  iffP (Occurs n a b k)
    (both (Ledger n a b (Stays n a b (Plan n a b k)) (Singles n a b (Plan n a b k)) (Plan n a b k))
      (eqN (Amount n (Plan n a b k)) k))))))

def InvoiceLaw : Prop :=
allN (fun n => allMap (fun r => allMap (fun z => allMap (fun c =>
  implies (Trade n r z) (implies (Price n r c)
    (implies (eqN (Amount n z) (Amount n c)) (eqN (Amount n z) (Limit n r))))))))

def WindowLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun i => allN (fun k =>
  implies (ltN i n) (iffP
    (someMap (fun f => both (Flows n a b f) (eqN (f (successor i)) k)))
    (both (Fits n a b)
      (both (leN (Base n a b (successor i)) k)
        (leN k (addN (Base n a b (successor i)) (least (Room n a b i) (Room n a b (successor i)))))))))))))



private theorem mass_step (b : View) (i : Nat) :
    accMass b (i+1)=accMass b i+b i := rfl

private theorem old_step (n : Nat) (a : View) (i : Nat) :
    Old n a (i+1)=Old n a i+Pad n a i := rfl

private theorem pad_end (n : Nat) (a : View) : Pad n a n=0 := by
  simp [Pad,sameN,choose,zero]

theorem balance_law : BalanceLaw := by
  intro n a b s t f i h hi
  unfold Ledger both eqN leN ltN allN implies addN successor zero at h
  unfold leN at hi
  unfold both eqN addN successor
  have split := h.2.1 i hi
  rw [old_step n a i]
  suffices accMass b (i+1) + f i = Old n a i + s i by omega
  induction i with
  | zero =>
    have a0 : Old n a 0=0 := rfl
    have b0 : accMass b (0+1)=b 0 := by simp [accMass]
    omega
  | succ i ih =>
    have q := h.2.1 i (by omega)
    have z := ih (by omega) q
    have w := h.2.2.2.1 i hi
    rw [mass_step b (i+1),old_step n a i]
    omega

theorem recover_law : RecoverLaw := by
  intro n a b s t f i h hi
  have l := balance_law n a b s t f i h hi
  unfold both eqN successor addN at l
  unfold Stays Singles both eqN subN successor addN
  omega

private theorem cuts_of {n a b s t f} (h : Ledger n a b s t f) : LocalCuts n a b f := by
  unfold LocalCuts Total allN both eqN leN implies addN successor zero
  refine ⟨?_,h.1,?_⟩
  · have e := balance_law n a b s t f n h (Nat.le_refl n)
    unfold both eqN successor addN at e
    have pad : Pad n a n=s n+t n+f (n+1) := h.2.1 n (Nat.le_refl n)
    have last : b (n+1)=f n := h.2.2.2.2
    rw [pad_end] at pad
    rw [mass_step b (n+1)]
    omega
  · intro i hi
    have l := balance_law _ _ _ _ _ _ i h hi
    unfold both eqN successor addN at l
    omega

private theorem from_cuts {n a b f} (p : LocalCuts n a b f) :
    Ledger n a b (Stays n a b f) (Singles n a b f) f := by
  unfold LocalCuts Total allN both eqN leN implies addN successor zero at p
  unfold Ledger Stays Singles both eqN allN implies leN ltN subN addN successor zero
  refine ⟨p.2.1,?_,?_,?_,?_⟩
  · intro i hi
    have w := p.2.2 i hi
    rw [old_step] at w ⊢ <;> omega
  · have a0 : Old n a 0=0 := rfl
    have b0 : accMass b (0+1)=b 0 := by simp [accMass]
    omega
  · intro i hi
    have u := p.2.2 i (by omega)
    have v := p.2.2 (i+1) hi
    rw [mass_step b (i+1)] at v ⊢
    omega
  · have h := p.2.2 n (Nat.le_refl n)
    have l := p.1
    have last := old_step n a n
    rw [pad_end] at last
    rw [mass_step b (n+1)] at l
    omega

theorem cuts_law : CutsLaw := by
  intro n a b f
  constructor
  · rintro ⟨s,t,h⟩
    exact cuts_of h
  · exact fun p => ⟨_,_,from_cuts p⟩

private theorem fits_of {n a b f} (h : LocalCuts n a b f) : Fits n a b := by
  unfold LocalCuts Total allN both eqN leN implies addN successor zero at h
  unfold Fits Total allN both eqN leN implies successor
  refine ⟨h.1,?_⟩
  intro i hi
  have q := h.2.2 i hi
  by_cases last : i=n
  · subst i
    have endStep := old_step n a n
    omega
  · have w := h.2.2 (i+1) (by omega)
    have bNext := mass_step b (i+1)
    omega

private theorem base_ok {n a b} (p : Fits n a b) : LocalCuts n a b (Base n a b) := by
  unfold Fits Total allN both eqN leN implies successor at p
  unfold LocalCuts Total allN both eqN leN implies addN Base successor subN zero
  refine ⟨p.1,Nat.zero_sub _,?_⟩
  intro i hi
  have w := p.2 i hi
  have l := old_step n a i
  have r := mass_step b (i+1)
  omega

theorem baseline_law : BaselineLaw := by
  intro n a b
  exact ⟨fun h => from_cuts (base_ok h),fun h => fits_of (cuts_of h)⟩

theorem reports_law : ReportsLaw := by
  intro n a b
  constructor
  · rintro ⟨f,h⟩
    exact fits_of ((cuts_law _ _ _ _).mp h)
  · exact fun h => ⟨_,_,_,(baseline_law _ _ _).mp h⟩

theorem lift_law : LiftLaw := by
  intro n a b z
  constructor
  · intro f
    have h := (cuts_law _ _ _ _).mp f
    refine ⟨fits_of h,?_,?_⟩
    · have t := h.2.1
      unfold Lift eqN addN zero at t
      exact (Nat.eq_zero_of_add_eq_zero_left t)
    · intro i hi
      have k := h.2.2 i hi
      unfold Lift both leN addN successor at k
      unfold Room Singles leN addN subN successor
      omega
  · rintro ⟨p,t⟩
    apply (cuts_law _ _ _ _).mpr
    have u := base_ok p
    refine ⟨p.1,?_,?_⟩
    · have b0 : Base n a b 0=0 := u.2.1
      have z0 : z 0=0 := t.1
      change Base n a b 0 + z 0 = 0
      omega
    · intro i hi
      have v := u.2.2 i hi
      have w := t.2 i hi
      unfold Room Singles leN addN subN successor at w
      unfold both leN addN successor at v
      unfold Lift both leN addN successor
      omega

theorem all_law : AllLaw := by
  intro n a b f p
  have h := (cuts_law _ _ _ _).mp p
  have lo (i : Nat) (hi : i≤n+1) : Base n a b i ≤ f i := by
    unfold Base subN successor
    by_cases last : i=n+1
    · subst i
      have t : Old n a (n+1) = accMass b (n+1+1) := h.1
      omega
    · have t : Old n a i ≤ accMass b (i+1)+f i := (h.2.2 i (by unfold leN;omega)).1
      omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · have t : f 0=0 := h.2.1
    unfold eqN Extra subN zero
    omega
  · intro i hi
    have t := h.2.2 i hi
    unfold both leN addN successor at t
    unfold leN at hi
    have l := lo i (by omega)
    have r := lo (i+1) (by omega)
    unfold Room Singles Extra leN addN subN successor
    omega
  · intro i hi
    unfold leN at hi
    exact (Nat.add_sub_of_le (lo i (by omega))).symm

private theorem edge_step (r : View) (i : Nat) :
    takeEdge r (i+1)=min (r i - takeEdge r i) (r (i+1)) := rfl

private theorem amount_step (f : View) (i : Nat) :
    Amount (i+1) f = Amount i f + f (i+1) := rfl

private theorem amount_zero (f : View) : Amount 0 f = f 0 := by
  change 0 + f 0 = f 0
  exact Nat.zero_add _

private theorem edge_bound (r : View) (n : Nat) : takeEdge r n≤r n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ i => exact Nat.min_le_right _ _

theorem greedy_law : GreedyLaw := by
  intro n r
  refine ⟨rfl,?_⟩
  intro i _
  change takeEdge r i+takeEdge r (i+1)≤r i
  rw [edge_step]
  have l := edge_bound r i
  omega

private theorem cost_bound {n : Nat} {r z c : View} (h : Trade n r z) (p : Price n r c) :
    Amount n z ≤ Amount n c ∧ (c n=r n → Amount n z+r n ≤ Amount n c+z n) := by
  unfold Trade allN implies eqN leN both addN zero successor at h
  unfold Price allN implies eqN leN ltN both either zero successor at p
  induction n with
  | zero =>
    rw [amount_zero,amount_zero]
    omega
  | succ n ih =>
    have ih' := ih ⟨h.1,fun i hi => h.2 i (by omega)⟩
      ⟨fun i hi => p.1 i (by omega),fun i hi => p.2 i (by omega)⟩
    have w := h.2 n (by omega)
    have t := h.2 (n+1) (by omega)
    have edge := p.2 n (by omega)
    rw [amount_step,amount_step]
    omega

theorem ceiling_law : CeilingLaw := by
  intro n r z c h p
  exact (cost_bound h p).1

private theorem sum_same {m : Nat} {u v : View} (h : ∀ i, i<m → u i=v i) :
    accMass u m=accMass v m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mass_step u m,mass_step v m,ih (fun i hi => h i (by omega)),h m (by omega)]

private theorem extend_price {r c : View} {n : Nat} (p : Price n r c) (x : Nat)
    (hx : x=0 ∨ x=r (n+1)) (e : c n=r n ∨ x=r (n+1)) :
    ∃ d, Price (n+1) r d ∧ Amount (n+1) d=Amount n c+x ∧ d (n+1)=x := by
  let d : View := fun i => if i≤n then c i else x
  have a (i) (hi : i≤n) : d i=c i := ite_eq_left hi
  have b : d (n+1)=x := ite_eq_right (by omega)
  have w : Amount n d=Amount n c := sum_same (fun i hi => a i (Nat.le_of_lt_succ hi))
  refine ⟨d,⟨?_,?_⟩,by rw [amount_step,w,b],b⟩
  · intro i hi
    change i≤n+1 at hi
    change d i=0 ∨ d i=r i
    by_cases z : i=n+1
    · subst i;rw [b];exact hx
    · rw [a i (by omega)]
      exact p.1 i (by unfold leN;omega)
  · intro i hi
    change i<n+1 at hi
    change d i=r i ∨ d (i+1)=r (i+1)
    rw [a i (by omega)]
    by_cases z : i=n
    · subst i;rw [b];exact e
    · rw [a (i+1) (by omega)]
      exact p.2 i (by unfold ltN;omega)

private theorem priced (n : Nat) (r : View) :
    (∃ c,Price n r c ∧ Amount n c=Limit n r) ∧
    (∃ c,Price n r c ∧ Amount n c+takeEdge r n=Limit n r+r n ∧ c n=r n) := by
  induction n with
  | zero =>
    have z (c : View) (a : c 0=0 ∨ c 0=r 0) : Price 0 r c := by
      refine ⟨?_,?_⟩
      · intro i hi
        change i≤0 at hi
        have e : i=0 := by omega
        subst i;exact a
      · intro i hi
        exact False.elim ((Nat.not_lt_zero i) hi)
    refine ⟨⟨fun _ => 0,z _ (.inl rfl),rfl⟩,r,z _ (.inr rfl),?_,rfl⟩
    unfold Limit
    rw [amount_zero,amount_zero]
    change r 0+0=0+r 0
    omega
  | succ i ih =>
    obtain ⟨⟨c,h,v⟩,⟨d,g,w,j⟩⟩ := ih
    obtain ⟨x,a,b,e⟩ := extend_price h (r (i+1)) (.inr rfl) (.inr rfl)
    obtain ⟨y,q,t,_⟩ := extend_price g 0 (.inl rfl) (.inl j)
    have m : Limit (i+1) r = Limit i r + takeEdge r (i+1) := rfl
    have step := edge_step r i
    have lo := edge_bound r i
    refine ⟨?_,x,a,by omega,e⟩
    by_cases l : r i-takeEdge r i ≤ r (i+1)
    · exact ⟨y,q,by omega⟩
    · exact ⟨x,a,by omega⟩

theorem cover_law : CoverLaw := by
  intro n r
  exact (priced n r).1

theorem clip_law : ClipLaw := by
  intro n r k
  have clip (i) : Clipped r k i ≤ takeEdge r i := by
    unfold Clipped subN least Amount successor
    rw [mass_step (takeEdge r) i]
    omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact Nat.eq_zero_of_le_zero (clip 0)
  · intro i hi
    exact Nat.le_trans (Nat.add_le_add (clip i) (clip (i+1))) ((greedy_law n r).2 i hi)
  · change Amount n (Clipped r k)=min k (Amount n (takeEdge r))
    have step (i) : Clipped r k (i+1) =
        min k (Amount (i+1) (takeEdge r)) - min k (Amount i (takeEdge r)) := rfl
    induction n with
    | zero =>
      rw [amount_zero,amount_zero]
      have q := clip 0
      change Clipped r k 0 ≤ 0 at q
      change Clipped r k 0 = min k 0
      omega
    | succ i ih =>
      rw [amount_step,step,ih,amount_step (takeEdge r)]
      omega

private theorem sum_add {n : Nat} {f u v : View}
    (h : ∀ i, i≤n → f i=u i+v i) :
    Amount n f=Amount n u+Amount n v := by
  induction n with
  | zero => rw [amount_zero,amount_zero,amount_zero,h 0 (Nat.le_refl 0)]
  | succ n ih =>
    have q := ih (fun i hi => h i (by omega))
    have v' := h (n+1) (Nat.le_refl _)
    rw [amount_step,amount_step u,amount_step v]
    omega

private theorem at_most {n r z} (p : Trade n r z) : Amount n z ≤ Limit n r := by
  obtain ⟨c,t,h⟩ := cover_law n r
  have w : Amount n c=Limit n r := h
  rw [← w]
  exact ceiling_law n r z c p t

theorem range_law : RangeLaw := by
  intro n a b k
  unfold iffP both leN High addN
  constructor
  · rintro ⟨f,h,e⟩
    have fit := (reports_law _ _ _).mp ⟨f,h⟩
    obtain ⟨legal,v⟩ := all_law n a b f h
    have bill : Amount n f=Low n a b+Amount n (Extra n a b f) :=
      sum_add (u:=Base n a b) (fun i hi => v i hi)
    have w := at_most legal
    change Amount n f=k at e
    exact ⟨fit,by omega⟩
  · rintro ⟨fit,l,u⟩
    obtain ⟨p,t⟩ := clip_law n (Room n a b) (k-Low n a b)
    refine ⟨_,(lift_law _ _ _ _).mpr ⟨fit,p⟩,?_⟩
    have sum : Amount n (Lift n a b (Clipped (Room n a b) (k-Low n a b))) =
        Low n a b + Amount n (Clipped (Room n a b) (k-Low n a b)) :=
      sum_add (u:=Base n a b) (fun _ _ => rfl)
    unfold eqN least at t
    unfold eqN
    omega

private theorem zero_amount {n f} : Amount n f=0 ↔ ∀ i,i≤n → f i=0 := by
  induction n with
  | zero =>
    rw [amount_zero]
    exact ⟨fun q i h => by rw [show i=0 by omega];exact q,fun p => p 0 (by omega)⟩
  | succ n ih =>
    rw [amount_step]
    constructor
    · intro h i hi
      by_cases l : i=n+1
      · rw [l];omega
      · exact ih.mp (by omega) i (by omega)
    · intro h
      have t := h (n+1) (Nat.le_refl _)
      have v := ih.mpr (fun i hi => h i (by omega))
      omega

theorem gap_law : GapLaw := by
  intro n r
  unfold iffP eqN Limit Apart allN implies ltN either zero successor
  unfold eqN
  rw [zero_amount]
  constructor
  · intro h i hi
    have t := h i (by omega)
    have u := h (i+1) hi
    rw [edge_step,t] at u
    omega
  · intro h i hi
    cases i with
    | zero => rfl
    | succ i =>
      have q := h i hi
      rw [edge_step]
      omega

private theorem same_counts {n a b} (p : Fits n a b) (u : UniqueLedger n a b) :
    Low n a b=High n a b := by
  have l : Low n a b≤High n a b := Nat.le_add_right _ _
  obtain ⟨f,⟨s,t,left⟩,lo⟩ := (range_law n a b (Low n a b)).mpr ⟨p,Nat.le_refl _,l⟩
  obtain ⟨g,⟨v,w,right⟩,hi⟩ := (range_law n a b (High n a b)).mpr ⟨p,l,Nat.le_refl _⟩
  have e : Amount n f=Amount n g :=
    sum_same (fun i h => (u s t f v w g left right i (Nat.le_of_lt_succ h)).2.2)
  exact Eq.trans (Eq.symm lo) (Eq.trans e hi)

private theorem fixed {n a b f} (p : Limit n (Room n a b)=0) (h : Flows n a b f)
    (i : Nat) (hi : i≤n) : f i=Base n a b i := by
  obtain ⟨z,w⟩ := all_law _ _ _ _ h
  have cost := at_most z
  have e := (zero_amount (n:=n) (f:=Extra n a b f)).mp (by omega) i hi
  have t : f i=Base n a b i + Extra n a b f i := w i hi
  omega

private theorem forced {n a b} (p : Limit n (Room n a b)=0) : UniqueLedger n a b := by
  intro s t f u v g h k i hi
  unfold leN at hi
  have names (j : Nat) (hj : j≤n) : f j=g j :=
    (fixed p ⟨s,t,h⟩ j hj).trans (fixed p ⟨u,v,k⟩ j hj).symm
  have l := balance_law _ _ _ _ _ _ i h hi
  have r := balance_law _ _ _ _ _ _ i k hi
  have current := names i hi
  unfold both eqN addN successor at l r
  unfold both eqN
  by_cases last : i=n
  · subst i
    have x : Pad n a n=s n+t n+f (n+1) := h.2.1 n (Nat.le_refl _)
    have y : Pad n a n=u n+v n+g (n+1) := k.2.1 n (Nat.le_refl _)
    rw [pad_end] at x y
    omega
  · have nextName := names (i+1) (by omega)
    omega

theorem count_law : CountLaw := by
  intro n a b h
  refine ⟨same_counts h,?_⟩
  intro t
  unfold eqN High addN at t
  exact forced (by omega)

theorem unique_law : UniqueLaw := by
  intro n a b h
  have l : Low n a b=High n a b ↔ Limit n (Room n a b)=0 := by
    unfold High addN
    omega
  exact Iff.trans (count_law n a b h) (Iff.trans l (gap_law _ _))

theorem plan_law : PlanLaw := by
  intro n a b k
  constructor
  · intro p
    obtain ⟨fit,l,h⟩ := (range_law n a b k).mp p
    obtain ⟨q,t⟩ := clip_law n (Room n a b) (k-Low n a b)
    have f : Flows n a b (Plan n a b k) := (lift_law _ _ _ _).mpr ⟨fit,q⟩
    refine ⟨from_cuts ((cuts_law _ _ _ _).mp f),?_⟩
    have sum : Amount n (Plan n a b k)=Low n a b+Amount n (Clipped (Room n a b) (k-Low n a b)) :=
      sum_add (u:=Base n a b) (fun _ _ => rfl)
    unfold eqN least at t
    unfold leN High addN at h
    unfold leN at l
    unfold eqN
    omega
  · rintro ⟨h,w⟩
    exact ⟨_,⟨_,_,h⟩,w⟩

theorem invoice_law : InvoiceLaw := by
  intro n r z c t p cost
  have u := at_most t
  have v : Limit n r ≤ Amount n c := ceiling_law _ _ _ _ (greedy_law n r) p
  unfold eqN at cost ⊢
  omega

private theorem pulse_ok {n i k : Nat} {r : View} (a : k≤r i) (b : k≤r (i+1)) :
    Trade n r (Pulse i k) := by
  refine ⟨?_,?_⟩
  · simp [Pulse,choose,sameN,eqN,zero,successor]
  · intro j _
    unfold Pulse leN addN successor choose sameN zero
    simp only [decide_eq_true_iff]
    by_cases e : j=i+1
    · subst j;simp;exact b
    · by_cases h : j=i
      · subst j;simp;exact a
      · simp [e,h]

theorem window_law : WindowLaw := by
  intro n a b i k hi
  unfold ltN at hi
  constructor
  · rintro ⟨f,p,t⟩
    obtain ⟨u,v⟩ := all_law n a b f p
    have l := u.2 i (Nat.le_of_lt hi)
    have r := u.2 (i+1) hi
    have w := v (i+1) hi
    refine ⟨(reports_law _ _ _).mp ⟨f,p⟩,?_⟩
    unfold eqN successor at t
    unfold leN addN successor at l r
    unfold eqN Lift addN at w
    unfold both leN addN least successor
    omega
  · rintro ⟨fit,l,h⟩
    unfold leN addN least successor at h
    unfold leN successor at l
    let q := k-Base n a b (i+1)
    have ok : Trade n (Room n a b) (Pulse i q) :=
      pulse_ok (by unfold q;omega) (by unfold q;omega)
    refine ⟨_,(lift_law _ _ _ _).mpr ⟨fit,ok⟩,?_⟩
    simp [eqN,Lift,Pulse,addN,choose,sameN,successor,q,Nat.add_sub_of_le l]

end TwoMore
