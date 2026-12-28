import LineItems

/-! Picture Day. Bins are exact natural units on one common scale. -/
namespace PictureDay
open RunNames LineItems

def accMass (a : View) : Nat → Nat
  | 0 => 0
  | i+1 => accMass a i + a i

def subN (x y : Nat) := x - y
def mulN (x y : Nat) := x * y

def Panel : Nat → View → View → View → View → Prop :=
fun n a b s y => both
  (allN (fun i => implies (leN i n) (eqN (a i) (addN (s i) (y i)))))
  (both (eqN (b zero) (s zero))
  (both (allN (fun i => implies (ltN i n)
    (eqN (b (successor i)) (addN (y i) (s (successor i))))))
    (eqN (b (successor n)) (y n))))

def Possible : Nat → View → View → Prop :=
fun n a b => someMap (fun s => someMap (fun y => Panel n a b s y))

def Fits : Nat → View → View → Prop :=
fun n a b => both
  (eqN (accMass a (successor n)) (accMass b (successor (successor n))))
  (allN (fun i => implies (leN i n) (both
    (leN (accMass a i) (accMass b (successor i)))
    (leN (accMass b (successor i)) (accMass a (successor i))))))

def Silent : View → View → View :=
fun a b i => subN (accMass b (successor i)) (accMass a i)

def Spoke : View → View → View :=
fun a b i => subN (accMass a (successor i)) (accMass b (successor i))

def Balanced : Nat → View → View → Prop :=
fun n b y => allN (fun i => implies (leN i n)
  (eqN (mulN (successor n) (y i)) (mulN (successor i) (b (successor i)))))

def Omit : Nat → View → View → Prop :=
fun n a b => allN (fun i => implies (leN i n)
  (eqN (mulN (successor n) (a i))
    (addN (mulN (subN (successor n) i) (b i)) (mulN (successor i) (b (successor i))))))

def Flips : View → View → Nat → Prop :=
fun s y k => someN (fun x => someN (fun z => both (leN x (s one))
  (both (leN z (y one)) (eqN k (addN (addN (y zero) (s two)) (addN x z))))))

def Span : View → View → Nat → Prop :=
fun s y k => both (leN (addN (y zero) (s two)) k)
  (leN k (addN (addN (y zero) (s two)) (addN (s one) (y one))))

def AtomTable : View → View → View → Prop :=
fun c s y => both (eqN (s zero) (c zero)) (both (eqN (y zero) (c one))
  (both (eqN (s one) (addN (c two) (c four))) (both (eqN (y one) (addN (c three) (c five)))
  (both (eqN (s two) (c six)) (eqN (y two) (c (successor six)))))))

def Difference : View → Nat :=
fun c => addN (addN (c one) (c six)) (addN (c four) (c three))

def Realizes : View → View → Nat → Prop :=
fun a b k => someMap (fun s => someMap (fun y => someMap (fun c =>
  both (Panel two a b s y) (both (AtomTable c s y) (eqN (Difference c) k)))))

def Copiable : View → View → Prop :=
fun a b => Realizes a b zero

def Fold : View → View → Prop :=
fun a b => both (eqN (a zero) (b zero)) (both
  (eqN (a one) (addN (b one) (b two))) (eqN (a two) (b three)))

def RowThree : Nat → Nat → Nat → View :=
fun p q r i => choose (sameN i zero) p (choose (sameN i one) q r)

def RowFour : Nat → Nat → Nat → Nat → View :=
fun p q r t i => choose (sameN i three) t (RowThree p q r i)

def FlatOld : View :=
RowThree zero one zero

def PeachOnly : View :=
RowFour zero zero one zero

def PearOnly : View :=
RowFour zero one zero zero

def RepeatMass : Nat → View → View :=
fun n b i => mulN (successor n) (b i)

def RemovedSilent : Nat → View → View :=
fun n b i => mulN (subN (successor n) i) (b i)

def RemovedVoice : View → View :=
fun b i => mulN (successor i) (b (successor i))

def RandomDrop : Nat → View → View :=
fun n b i => addN (RemovedSilent n b i) (RemovedVoice b i)

def DeskA : View :=
RowThree 76 72 44

def DeskB : View :=
RowFour 55 63 45 29

def CrossingLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y => allN (fun i =>
  implies (Panel n a b s y) (implies (leN i n)
    (both (eqN (accMass b (successor i)) (addN (accMass a i) (s i)))
      (eqN (accMass a (successor i)) (addN (accMass b (successor i)) (y i)))))))))))

def NecessaryLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y =>
  implies (Panel n a b s y) (Fits n a b))))))

def BuildLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  implies (Fits n a b) (Panel n a b (Silent a b) (Spoke a b)))))

def CompatibilityLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b =>
  iffP (Possible n a b) (Fits n a b))))

def RecoverLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y => allN (fun i =>
  implies (Panel n a b s y) (implies (leN i n)
    (both (eqN (s i) (Silent a b i)) (eqN (y i) (Spoke a b i))))))))))

def UniqueLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y => allMap (fun u => allMap (fun v => allN (fun i =>
  implies (Panel n a b s y) (implies (Panel n a b u v)
    (implies (leN i n) (both (eqN (s i) (u i)) (eqN (y i) (v i)))))))))))))

def OmitLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allMap (fun s => allMap (fun y =>
  implies (Panel n a b s y) (iffP (Omit n a b) (Balanced n b y)))))))

def ProjectionLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun c => allMap (fun b => allN (fun i =>
  implies (Omit n a b) (implies (Omit n c b)
    (implies (leN i n) (eqN (a i) (c i)))))))))

def RandomLaw : Prop :=
allN (fun n => allMap (fun b =>
  both (Panel n (RandomDrop n b) (RepeatMass n b) (RemovedSilent n b) (RemovedVoice b))
    (Omit n (RandomDrop n b) (RepeatMass n b))))

def IntervalLaw : Prop :=
allMap (fun s => allMap (fun y => allN (fun k =>
  iffP (Flips s y k) (Span s y k))))

def AtomsLaw : Prop :=
allMap (fun s => allMap (fun y => allN (fun k =>
  iffP (someMap (fun c => both (AtomTable c s y) (eqN (Difference c) k)))
    (Flips s y k))))

def SharpLaw : Prop :=
allMap (fun a => allMap (fun b => allN (fun k =>
  iffP (Realizes a b k)
    (both (Fits two a b) (Span (Silent a b) (Spoke a b) k)))))

def CopyLaw : Prop :=
allMap (fun a => allMap (fun b =>
  iffP (Copiable a b) (Fold a b)))

def ReverseLaw : Prop :=
allMap (fun a => allMap (fun b =>
  implies (Fold a b) (iffP (eqN (b one) (b two))
    (both (eqN (a one) (mulN two (b one))) (eqN (a one) (mulN two (b two)))))))

def ClashLaw : Prop :=
allMap (fun a => allMap (fun b =>
  implies (Copiable a b) (iffP (Omit two a b)
    (both (eqN (b one) zero) (eqN (b two) zero)))))

def ForkLaw : Prop :=
both (Copiable FlatOld PeachOnly) (both (Copiable FlatOld PearOnly)
    (neN (PeachOnly two) (PearOnly two)))

def DustLaw : Prop :=
both (Omit two DeskA DeskB) (both (eqN (Spoke DeskA DeskB zero) 21)
  (allN (fun k => iffP (Realizes DeskA DeskB k)
    (both (leN 36 k) (leN k 108)))))



private theorem mass_step (a : View) (i : Nat) :
    accMass a (i+1) = accMass a i + a i := rfl

theorem crossing_law : CrossingLaw := by
  intro n a b s y i h hi
  unfold Panel both allN implies leN ltN eqN addN zero successor at h
  unfold leN at hi
  unfold both eqN successor addN
  induction i with
  | zero =>
    have a0 := h.1 0 (Nat.zero_le n)
    simp only [accMass]
    omega
  | succ i ih =>
    obtain ⟨_,right⟩ := ih (by omega)
    have aa := h.1 (i+1) hi
    have bb := h.2.2.1 i (by omega)
    rw [mass_step b (i+1),mass_step a (i+1)]
    omega

theorem necessary_law : NecessaryLaw := by
  intro n a b s y h
  have close : b (n+1)=y n := h.2.2.2
  unfold Fits both eqN allN implies leN successor
  constructor
  · have t : accMass a (n+1)=accMass b (n+1)+y n :=
      (crossing_law n a b s y n h (Nat.le_refl _)).2
    rw [mass_step b (n+1),close,t]
  · intro i hi
    have l := crossing_law n a b s y i h hi
    unfold both eqN successor addN at l
    omega

theorem build_law : BuildLaw := by
  intro n a b h
  unfold Fits both eqN allN implies leN successor at h
  unfold Panel both eqN allN implies leN ltN successor addN zero Silent Spoke subN
  unfold successor
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hi' := h.2 i hi
    rw [mass_step a i] at hi' ⊢
    omega
  · simp [accMass]
  · intro i hi
    have u := h.2 i (by omega)
    have v := h.2 (i+1) (by omega)
    rw [mass_step b (i+1)] at v ⊢
    omega
  · have u := h.1
    rw [mass_step b (n+1)] at u
    omega

theorem compatibility_law : CompatibilityLaw := by
  intro n a b
  constructor
  · rintro ⟨s,y,h⟩
    exact necessary_law _ _ _ _ _ h
  · exact fun h => ⟨_,_,build_law n a b h⟩

theorem recover_law : RecoverLaw := by
  intro n a b s y i h hi
  have u := crossing_law _ _ _ _ _ i h hi
  unfold both eqN successor addN at u
  unfold both eqN Silent Spoke subN successor
  omega

theorem unique_law : UniqueLaw := by
  intro n a b s y u v i h g hi
  obtain ⟨x,z⟩ := recover_law _ _ _ _ _ i h hi
  obtain ⟨c,d⟩ := recover_law _ _ _ _ _ i g hi
  exact ⟨Eq.trans x (Eq.symm c),Eq.trans z (Eq.symm d)⟩

private theorem pieces (n i x : Nat) (hi : i ≤ n+1) :
    (n+1)*x = i*x + (n+1-i)*x := by
  rw [← Nat.add_mul,Nat.add_sub_of_le hi]

private theorem quiet {n : Nat} {a b s y : View} (h : Panel n a b s y)
    (i : Nat) (hi : i≤n)
    (prev : ∀ j : Nat, i=j+1 → (n+1)*y j=(j+1)*b (j+1)) :
    (n+1)*s i=(n+1-i)*b i := by
  cases i with
  | zero =>
    have first : b 0=s 0 := h.2.1
    rw [first,Nat.sub_zero]
  | succ j =>
    have step : b (j+1) = y j + s (j+1) := h.2.2.1 j hi
    have e := pieces n (j+1) (b (j+1)) (by omega)
    have t : (n+1)*b (j+1)=(n+1)*y j+(n+1)*s (j+1) := by rw [step,Nat.mul_add]
    have w := prev j rfl
    omega

theorem omit_law : OmitLaw := by
  intro n a b s y h
  have row (i : Nat) (hi : i≤n) : (n+1)*a i = (n+1)*s i + (n+1)*y i := by
    have r : a i=s i+y i := h.1 i hi
    rw [r,Nat.mul_add]
  unfold iffP Omit Balanced allN implies leN eqN successor mulN addN subN
  constructor
  · intro p i hi
    induction i with
    | zero =>
      have z := quiet h 0 hi (by intros;omega)
      have e := row 0 hi
      have r := p 0 hi
      omega
    | succ i ih =>
      have z := quiet h (i+1) hi (by intro j u; have : j=i := Nat.succ.inj u.symm; subst j; exact ih (by omega))
      have e := row (i+1) hi
      have r := p (i+1) hi
      omega
  · intro p i hi
    rw [row i hi,quiet h i hi (fun j hj => p j (by omega)),p i hi]

theorem projection_law : ProjectionLaw := by
  intro n a c b i f g hi
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (Eq.trans (f i hi) (Eq.symm (g i hi)))

theorem random_law : RandomLaw := by
  intro n b
  have pan : Panel n (RandomDrop n b) (RepeatMass n b) (RemovedSilent n b) (RemovedVoice b) := by
    refine ⟨fun _ _ => rfl,rfl,?_,rfl⟩
    intro i hi
    exact pieces n (i+1) (b (i+1)) (Nat.succ_le_succ (Nat.le_of_lt hi))
  refine ⟨pan,(omit_law _ _ _ _ _ pan).mpr ?_⟩
  intro i _
  exact Nat.mul_left_comm _ _ _

theorem interval_law : IntervalLaw := by
  intro s y k
  unfold iffP Flips Span someN both eqN leN addN
  constructor
  · rintro ⟨x,z,h,j,e⟩
    omega
  · intro p
    let u := k - (y zero + s two)
    exact ⟨min u (s one),u - s one,by unfold u;omega⟩

theorem atoms_law : AtomsLaw := by
  intro s y k
  unfold iffP someMap both AtomTable Difference eqN addN Flips someN leN
  unfold both eqN addN zero one two three four five six successor
  constructor
  · rintro ⟨c,h,d⟩
    exact ⟨c 4,c 3,by omega⟩
  · rintro ⟨x,z,h,j,e⟩
    let c : View
      | 0 => s 0
      | 1 => y 0
      | 2 => s 1 - x
      | 3 => z
      | 4 => x
      | 5 => y 1 - z
      | 6 => s 2
      | _ => y 2
    refine ⟨c,?_⟩
    change (s 0 = s 0 ∧ y 0 = y 0 ∧ s 1 = s 1 - x + x ∧ y 1 = z + (y 1 - z) ∧
      s 2 = s 2 ∧ y 2 = y 2) ∧ y 0 + s 2 + (x+z) = k
    omega

theorem sharp_law : SharpLaw := by
  intro a b k
  constructor
  · rintro ⟨s,y,c,h,p⟩
    have range := (interval_law s y k).mp ((atoms_law s y k).mp ⟨c,p⟩)
    have t := recover_law _ _ _ _ _ zero h (by unfold leN; decide)
    have u := recover_law _ _ _ _ _ one h (by unfold leN; decide)
    have v := recover_law _ _ _ _ _ two h (by unfold leN; decide)
    refine ⟨necessary_law _ _ _ _ _ h,?_⟩
    unfold Span at range ⊢
    unfold both eqN at t u v
    rw [← t.2,← v.1,← u.1,← u.2]
    exact range
  · rintro ⟨f,r⟩
    obtain ⟨c,t⟩ := (atoms_law _ _ _).mpr ((interval_law _ _ _).mpr r)
    exact ⟨_,_,c,build_law _ _ _ f,t⟩

private theorem through_two (P : Nat → Prop) :
    (∀ i,i≤2 → P i) ↔ (P 0 ∧ P 1 ∧ P 2) := by
  constructor
  · exact fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
  · rintro ⟨x,y,z⟩ i hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl|rfl|rfl <;> assumption

theorem copy_law : CopyLaw := by
  intro a b
  change Realizes a b 0 ↔ Fold a b
  have h : Realizes a b 0 ↔ Fits 2 a b ∧ Span (Silent a b) (Spoke a b) 0 :=
    sharp_law a b 0
  rw [h]
  unfold Fits Fold Span Spoke Silent both allN implies leN eqN subN addN successor zero one two three
  rw [through_two]
  simp only [accMass]
  omega

theorem reverse_law : ReverseLaw := by
  intro a b f
  unfold Fold both eqN addN two at f
  unfold iffP eqN both mulN two
  omega

theorem clash_law : ClashLaw := by
  intro a b c
  have f := (copy_law a b).mp c
  unfold Fold both eqN addN zero one two three at f
  unfold iffP Omit allN implies both eqN leN successor addN subN mulN zero one two
  rw [through_two]
  dsimp
  omega

theorem fork_law : ForkLaw := by
  refine ⟨(copy_law _ _).mpr ?_,(copy_law _ _).mpr ?_,?_⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact Nat.one_ne_zero

theorem dust_law : DustLaw := by
  refine ⟨?_,rfl,?_⟩
  · change ∀ i, i≤2 → 3*DeskA i = (3-i)*DeskB i + (i+1)*DeskB (i+1)
    rw [through_two]
    exact ⟨rfl,rfl,rfl⟩
  · intro k
    have f : Fits two DeskA DeskB := by
      unfold Fits both eqN allN implies leN two
      rw [through_two]
      decide +kernel
    exact Iff.trans (sharp_law DeskA DeskB k) (and_iff_right f)

end PictureDay
