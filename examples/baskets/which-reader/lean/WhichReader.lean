import RunNames
namespace WhichReader
open RunNames

abbrev View := Nat → Nat
abbrev Shelf := List Nat
def ten := 10
def before (x y : Nat) := decide (x < y)
def minus (x y : Nat) := x - y
def someN (P : Nat → Prop) := ∃ i, P i
def num (l : Shelf) := l.length
def entries (n : Nat) := List.range n
def get (l : Shelf) (i : Nat) := l[i]?.getD 0
def keep (l : Shelf) (f : Nat → Bool) := l.filter f
def project (f : View) (l : Shelf) := l.map f
def member (l : Shelf) (x : Nat) := x ∈ l
def maximum (l : Shelf) := l.foldr Nat.max 0
def bothList (a b : Nat) (l : Shelf) := a :: b :: l
def emptyList : Shelf := []
def distinct : Shelf → Shelf
  | [] => []
  | a :: l => if a ∈ l then distinct l else a :: distinct l
def position (l : Shelf) (x : Nat) := l.idxOf x
def triv (i : Nat) := i
def anyone (_i : Nat) := 0

def Possible : Nat → View → View → Nat → Shelf :=
fun n target seen r => distinct (project target
  (keep (entries n) (fun i => sameN (seen i) r)))

def Width : Nat → View → View → Nat :=
fun n target seen => maximum (project
  (fun i => num (Possible n target seen (seen i))) (entries n))

def Justified : Nat → View → View → Nat → Nat → Prop :=
fun n target seen r a => both
  (someN (fun i => both (ltN i n) (eqN (seen i) r)))
  (allN (fun i => implies (ltN i n) (implies (eqN (seen i) r) (eqN (target i) a))))

def OneAnswer : Shelf → Nat → Prop :=
fun l a => both (member l a) (allN (fun v => implies (member l v) (eqN v a)))

def Encode : Nat → View → View → View → Nat → Prop :=
fun n target seen sensor slots => someJoin (fun code =>
  both (Fits n slots (fun i => code (seen i) (sensor i)))
    (Solves n target seen (fun i => code (seen i) (sensor i))))

def Blind : Nat → View → View → View → Nat → Prop :=
fun n target seen sensor slots => someMap (fun code =>
  both (Fits n slots (fun i => code (sensor i)))
    (Solves n target seen (fun i => code (sensor i))))

def Color : Nat → View → View → View → View → Prop :=
fun n target seen sensor paint =>
  allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (eqN (seen i) (seen j)) (implies (neN (target i) (target j))
      (neN (paint (sensor i)) (paint (sensor j))))))))

def Budget : Nat → View → View → View → Nat → Prop :=
fun n target seen sensor bits => Encode n target seen sensor (power bits)

def Sharp : Nat → View → View → Nat → Prop :=
fun n target seen b => both (Budget n target seen triv (successor b))
  (deny (Budget n target seen triv b))

def SixRows : Nat → Nat → Nat → Nat → Nat → Nat → View :=
fun a b c d e f => get (bothList a b (bothList c d (bothList e f emptyList)))

def Edition : View :=
SixRows zero zero one one two two

def Profile : View :=
SixRows zero one zero one zero one

def Image : View :=
SixRows zero one two three two three

def Warning : View :=
SixRows zero zero one one one one

def Active : View :=
fun i => choose (before i six) (Image i) four

def Copied : View :=
fun i => choose (before i six) (Image i) (minus i six)

def Corner : View :=
SixRows zero one one two two zero

def Panel : View :=
SixRows zero zero one one two two

def Launched : View :=
fun i => choose (before i six) one zero

def MembershipLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allN (fun r => allN (fun a => 
  iffP (member (Possible n target seen r) a)
    (someN (fun i => both (ltN i n) (both (eqN (seen i) r) (eqN (target i) a)))))))))

def VerdictLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allN (fun r => allN (fun a => 
  iffP (Justified n target seen r a) (OneAnswer (Possible n target seen r) a))))))

def EvidenceLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => 
  iffP (Solves n target seen sensor) (Refines n target seen sensor)))))

def ReceiptLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => 
  iffP (Recover n target seen) (NoMerge n target seen))))

def ReplayLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allMap (fun post => 
  implies (deny (Refines n target seen sensor))
    (deny (Solves n target seen (fun i => post (sensor i)))))))))

def WidthLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allN (fun slots => 
  iffP (leN (Width n target seen) slots)
    (allN (fun r => leN (num (Possible n target seen r)) slots))))))

def SlotBudgetLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allN (fun slots => 
  iffP (Encode n target seen sensor slots)
    (both (Refines n target seen sensor) (leN (Width n target seen) slots)))))))

def PriceLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allN (fun bits => 
  iffP (Budget n target seen sensor bits)
    (both (Refines n target seen sensor) (leN (Width n target seen) (power bits))))))))

def UnlimitedLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => 
  iffP (someN (fun slots => Encode n target seen sensor slots))
    (Refines n target seen sensor)))))

def UninformedLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allN (fun slots => 
  iffP (Blind n target seen sensor slots)
    (someMap (fun paint => both (Fits n slots (fun i => paint (sensor i)))
      (Color n target seen sensor paint))))))))

def WitnessLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => 
  implies (NoMerge n target sensor) (Solves n target seen sensor)))))

def PricesLaw : Prop :=
both (eqN (Width six Image anyone) four)
    (both (eqN (Width six Edition anyone) three) (eqN (Width six triv anyone) six))

def ImagePriceLaw : Prop :=
Sharp six Image anyone one

def CommitPriceLaw : Prop :=
Sharp six Edition anyone one

def BuildPriceLaw : Prop :=
Sharp six triv anyone two

def ControlPriceLaw : Prop :=
Sharp six Image Warning zero

def OneMoreLaw : Prop :=
both (Sharp six Edition Image zero) (Sharp six triv Image zero)

def SameReceiptLaw : Prop :=
both (deny (Recover six Image anyone)) (deny (Recover six Edition anyone))

def SameImageLaw : Prop :=
both (eqN (Image two) (Image four))
  (both (neN (Edition two) (Edition four))
    (deny (someN (fun slots => Encode six Edition anyone Image slots))))

def TwoLinksLaw : Prop :=
both (Solves six triv Edition Profile)
    (both (deny (Recover six triv Edition)) (deny (Recover six triv Profile)))

def ControlLaw : Prop :=
both (Solves six Image Warning Profile)
    (both (deny (Recover six Image Warning)) (deny (Recover six Image Profile)))

def RunOrCopyLaw : Prop :=
both (eqN (Copied zero) (Copied six))
    (both (neN (Active zero) (Active six))
      (deny (someN (fun slots => Encode ten Active anyone Copied slots))))

def PresenceLaw : Prop :=
both (eqN (Width ten Active anyone) five)
    (both (Sharp ten Active anyone two) (Sharp ten Active Copied zero))

def TriangleLaw : Prop :=
both (Budget six Corner Panel Corner one)
  (both (deny (Blind six Corner Panel Corner two))
    (Blind six Corner Panel Corner three))

def LiveLaw : Prop :=
both (Solves ten Active Copied Launched)
  (both (deny (Recover ten Active Copied)) (deny (Recover ten Active Launched)))

def CertaintyLaw : Prop :=
both (Justified six Edition Image zero zero)
  (both (deny (Justified six Edition Image two one))
        (deny (Justified six Edition Image four zero)))

private theorem mem_distinct (xs : Shelf) (a : Nat) : a ∈ distinct xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr,fun p => p.elim (fun e => e.symm ▸ h) id⟩
    · simp only [List.mem_cons, ih]

private theorem unique_distinct (xs : Shelf) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun hx => h ((mem_distinct _ _).mp hx),ih⟩

theorem membership_law : MembershipLaw := by
  intro n target seen r a
  unfold member Possible project keep entries
  rw [mem_distinct, List.mem_map]
  simp only [List.mem_filter, List.mem_range, sameN, decide_eq_true_eq]
  exact ⟨fun ⟨i,⟨hi,hs⟩,ha⟩ => ⟨i,hi,hs,ha⟩,fun ⟨i,hi,hs,ha⟩ => ⟨i,⟨hi,hs⟩,ha⟩⟩

theorem verdict_law : VerdictLaw := by
  intro n target seen r a
  constructor
  · rintro ⟨⟨i,hi,hs⟩,only⟩
    refine ⟨(membership_law _ _ _ _ _).mpr ⟨i,hi,hs,only i hi hs⟩,?_⟩
    intro v hv
    obtain ⟨j,hj,hsj,e⟩ := (membership_law _ _ _ _ _).mp hv
    exact (show target j = v from e).symm.trans (only j hj hsj)
  · rintro ⟨ha,only⟩
    obtain ⟨i,hi,hs,_⟩ := (membership_law _ _ _ _ _).mp ha
    exact ⟨⟨i,hi,hs⟩, fun j hj hjr => only _ ((membership_law _ _ _ _ _).mpr ⟨j,hj,hjr,rfl⟩)⟩

theorem evidence_law : EvidenceLaw := by
  exact refinement_law

theorem receipt_law : ReceiptLaw := by
  exact recover_law

theorem replay_law : ReplayLaw := by
  intro n target seen sensor post bad h
  apply bad
  exact fun i j hi hj s e => (evidence_law _ _ _ _).mp h i j hi hj s (congrArg post e)

private theorem max_le (l : Shelf) (k : Nat) :
    maximum l ≤ k ↔ ∀ v ∈ l, v ≤ k := by
  induction l with
  | nil => simp [maximum]
  | cons a l ih =>
    change max a (maximum l) ≤ k ↔ _
    simp only [Nat.max_le, ih, List.forall_mem_cons]

theorem width_law : WidthLaw := by
  intro n target seen slots
  constructor
  · intro h r
    cases shape : Possible n target seen r with
    | nil => exact Nat.zero_le _
    | cons a tail =>
      have mem : a ∈ Possible n target seen r := by rw [shape]; simp
      obtain ⟨i,hi,hs,_⟩ := (membership_law _ _ _ _ _).mp mem
      have same : seen i = r := hs
      rw [← shape,← same]
      exact (max_le _ slots).mp h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · intro h
    apply (max_le _ slots).mpr
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact h (seen i)

private theorem fits_width {n slots : Nat} {target seen tag : View}
    (fits : Fits n slots tag) (sol : Solves n target seen tag) : Width n target seen ≤ slots := by
  obtain ⟨read,h⟩ := sol
  apply (width_law n target seen slots).mpr
  intro r
  have sub : Possible n target seen r ⊆ (List.range slots).map (read r) := by
    intro a ha
    obtain ⟨i,hi,hs,he⟩ := (membership_law _ _ _ _ _).mp ha
    refine List.mem_map.mpr ⟨tag i,List.mem_range.mpr (fits i hi),?_⟩
    have e : seen i = r := hs
    rw [← e]
    exact (show read (seen i) (tag i) = target i from h i hi).trans he
  have v := (unique_distinct _).length_le_of_subset sub
  rw [List.length_map,List.length_range] at v
  exact v

private theorem at_position (l : Shelf) (v : Nat) (h : v ∈ l) :
    get l (position l v) = v := by
  have e := List.idxOf_lt_length_of_mem h
  unfold get position
  rw [List.getElem?_eq_getElem e,List.getElem_idxOf e]
  rfl

theorem slot_budget_law : SlotBudgetLaw := by
  intro n target seen sensor slots
  constructor
  · rintro ⟨code,fit,sol⟩
    refine ⟨?_,fits_width fit sol⟩
    intro i j hi hj hs hv
    apply (refinement_law _ _ _ _).mp sol i j hi hj hs
    unfold eqN at hs hv ⊢
    change code (seen i) (sensor i) = code (seen j) (sensor j)
    rw [hs,hv]
  · rintro ⟨adequate,bound⟩
    obtain ⟨read,hr⟩ := (refinement_law _ _ _ _).mpr adequate
    let table := Possible n target seen
    have listed : ∀ i, i < n → read (seen i) (sensor i) ∈ table (seen i) := by
      intro i hi
      have e : read (seen i) (sensor i) = target i := hr i hi
      exact (membership_law _ _ _ _ _).mpr ⟨i,hi,rfl,e.symm⟩
    refine ⟨fun r w => position (table r) (read r w),?_,fun r label => get (table r) label,?_⟩
    · intro i hi
      exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (listed i hi))
        ((width_law _ _ _ _).mp bound (seen i))
    · intro i hi
      exact (at_position _ _ (listed i hi)).trans (hr i hi)

theorem price_law : PriceLaw := by
  exact fun n target seen sensor bits => slot_budget_law n target seen sensor (power bits)

theorem unlimited_law : UnlimitedLaw := by
  intro n target seen sensor
  constructor
  · rintro ⟨slots,h⟩
    exact ((slot_budget_law _ _ _ _ _).mp h).1
  · intro h
    exact ⟨_,(slot_budget_law _ _ _ _ _).mpr ⟨h,Nat.le_refl _⟩⟩

theorem uninformed_law : UninformedLaw := by
  intro n target seen sensor slots
  constructor
  · rintro ⟨paint,hf,hd⟩
    exact ⟨paint,hf,fun i j hi hj e d same => d ((refinement_law _ _ _ _).mp hd i j hi hj e same)⟩
  · rintro ⟨paint,hf,hc⟩
    refine ⟨paint,hf,(refinement_law _ _ _ _).mpr ?_⟩
    intro i j hi hj e h
    by_cases eq : target i = target j
    · exact eq
    · exact False.elim (hc i j hi hj e eq h)

theorem witness_law : WitnessLaw := by
  exact fun n t v s h => (refinement_law n t v s).mpr (fun i j hi hj _ => h i j hi hj)

theorem prices_law : PricesLaw := by
  exact ⟨rfl,rfl,rfl⟩

private theorem self_refines (n : Nat) (t v : View) : Refines n t v triv :=
  fun _ _ _ _ _ same => congrArg t same

private theorem sharp_from {n b : Nat} {t v : View}
    (lo : power b < Width n t v) (hi : Width n t v ≤ power (successor b)) :
    Sharp n t v b := by
  exact ⟨(price_law _ _ _ _ _).mpr ⟨self_refines _ _ _,hi⟩,
    fun h => Nat.not_le_of_lt lo (((price_law _ _ _ _ _).mp h).2)⟩

theorem image_price_law : ImagePriceLaw := by
  exact sharp_from (by decide) (by decide)

theorem commit_price_law : CommitPriceLaw := by
  exact sharp_from (by decide) (by decide)

theorem build_price_law : BuildPriceLaw := by
  exact sharp_from (by decide) (by decide)

theorem control_price_law : ControlPriceLaw := by
  exact sharp_from (by decide) (by decide)

theorem one_more_law : OneMoreLaw := by
  exact ⟨sharp_from (by decide) (by decide),sharp_from (by decide) (by decide)⟩

private theorem clash {n i j : Nat} {t s : View}
    (hi : i<n) (hj : j<n) (same : s i=s j) (ne : t i≠t j) : ¬ Recover n t s :=
  fun h => ne ((recover_law _ _ _).mp h i j hi hj same)

theorem same_receipt_law : SameReceiptLaw := by
  exact ⟨clash (i:=0) (j:=1) (by decide) (by decide) rfl (by decide),
    clash (i:=0) (j:=2) (by decide) (by decide) rfl (by decide)⟩

theorem same_image_law : SameImageLaw := by
  refine ⟨rfl,by unfold neN; decide,?_⟩
  intro h
  have wrong : 1 = 2 := (unlimited_law _ _ _ _).mp h 2 4
    (show 2 < 6 by decide) (show 4 < 6 by decide) rfl rfl
  contradiction

theorem two_links_law : TwoLinksLaw := by
  refine ⟨⟨fun rev profile => 2 * rev + profile,?_⟩,
    clash (i:=0) (j:=1) (by decide) (by decide) rfl (by decide),
    clash (i:=0) (j:=2) (by decide) (by decide) rfl (by decide)⟩
  intro i hi
  change i < 6 at hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst i <;> rfl

theorem control_law : ControlLaw := by
  refine ⟨⟨fun warning profile => 2 * warning + profile,?_⟩,
    clash (i:=0) (j:=1) (by decide) (by decide) rfl (by decide),
    clash (i:=0) (j:=2) (by decide) (by decide) rfl (by decide)⟩
  intro i hi
  change i < 6 at hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst i <;> rfl

theorem run_or_copy_law : RunOrCopyLaw := by
  refine ⟨rfl,by unfold neN; decide,?_⟩
  intro h
  have wrong : 0 = 4 := (unlimited_law _ _ _ _).mp h 0 6
    (show 0 < 10 by decide) (show 6 < 10 by decide) rfl rfl
  contradiction

theorem presence_law : PresenceLaw := by
  exact ⟨rfl,sharp_from (by decide) (by decide),sharp_from (by decide) (by decide)⟩

theorem triangle_law : TriangleLaw := by
  refine ⟨(price_law _ _ _ _ _).mpr ⟨?_,?_⟩,?_,?_⟩
  · exact fun _ _ _ _ _ x => x
  · unfold leN; decide
  · rintro ⟨code,fit,read⟩
    have hc := (refinement_law _ _ _ _).mp read
    have h0 : code 0 < 2 := fit 0 (show 0 < 6 by decide)
    have h1 : code 1 < 2 := fit 1 (show 1 < 6 by decide)
    have h2 : code 2 < 2 := fit 3 (show 3 < 6 by decide)
    have a : code 0 ≠ code 1 := fun h => (by decide : 0 ≠ 1)
      (hc 0 1 (show 0 < 6 by decide) (show 1 < 6 by decide) rfl h)
    have b : code 1 ≠ code 2 := fun h => (by decide : 1 ≠ 2)
      (hc 2 3 (show 2 < 6 by decide) (show 3 < 6 by decide) rfl h)
    have c : code 2 ≠ code 0 := fun h => (by decide : 2 ≠ 0)
      (hc 4 5 (show 4 < 6 by decide) (show 5 < 6 by decide) rfl h)
    omega
  · refine ⟨triv,?_,fun _ a => a,fun _ _ => rfl⟩
    intro i hi
    change i < 6 at hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases h with h|h|h|h|h|h <;> subst i <;> unfold ltN <;> decide

theorem live_law : LiveLaw := by
  refine ⟨⟨fun img fresh => if fresh=0 then 4 else img,?_⟩,
    clash (i:=0) (j:=6) (by decide) (by decide) rfl (by decide),
    clash (i:=0) (j:=1) (by decide) (by decide) rfl (by decide)⟩
  intro i hi
  change (if Launched i = 0 then 4 else Copied i) = Active i
  unfold Launched Copied Active before choose
  by_cases h : i < six <;> simp [h,one,zero,four]

theorem certainty_law : CertaintyLaw := by
  refine ⟨(verdict_law _ _ _ _ _).mpr ⟨?_,?_⟩,?_,?_⟩
  · exact (membership_law _ _ _ _ _).mpr ⟨0,show 0 < 6 by decide,rfl,rfl⟩
  · intro v hv
    change v ∈ ([0] : List Nat) at hv
    exact List.mem_singleton.mp hv
  · intro h
    have wrong : 2 = 1 := h.2 4 (show 4 < 6 by decide) rfl
    contradiction
  · intro h
    have bad := ((verdict_law _ _ _ _ _).mp h).1
    change 0 ∈ ([] : List Nat) at bad
    contradiction


end WhichReader
