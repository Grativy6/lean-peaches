import Retired

/-! The ledger fixes some values of A. Repeated claims are allowed.
    The root is implicit and always pays zero. -/
namespace CompleteTable
open RunNames Retired

abbrev Ledger := List (Seen × Nat)
def allLedger (p : Ledger → Prop) := ∀ l,p l
def noRows : Ledger := []
def post (x : Seen) (u : Nat) (l : Ledger) : Ledger := (x,u)::l
def has (l : Ledger) (x : Seen) (v : Nat) := (x,v) ∈ l
def gap (n : Nat) (x y : Seen) := count n (fun i => x i && !y i)
def lower (n : Nat) : Ledger → Rule
  | [],_ => 0
  | (x,u)::ls,y => max (u-gap n x y) (lower n ls y)
def upper (n : Nat) : Ledger → Rule
  | [],y => count n y
  | (x,u)::ls,y => min (u+gap n y x) (upper n ls y)

def Directed : Nat → Rule → Prop :=
fun n a => allSeen (fun x => allSeen (fun y => leN (a x) (addN (a y) (gap n x y))))

def Below : Nat → Ledger → Seen → Nat → Prop :=
fun n l x u => allSeen (fun y => allN (fun v =>
  implies (has l y v) (leN v (addN u (gap n y x)))))

def Above : Nat → Ledger → Seen → Nat → Prop :=
fun n l x u => both (leN u (count n x)) (allSeen (fun y => allN (fun v =>
  implies (has l y v) (leN u (addN v (gap n x y))))))

def Consistent : Nat → Ledger → Prop :=
fun n l => allSeen (fun x => allN (fun u => implies (has l x u) (Above n l x u)))

def FitsTable : Ledger → Rule → Prop :=
fun l a => allSeen (fun x => allN (fun u => implies (has l x u) (eqN (a x) u)))

def Completion : Nat → Ledger → Rule → Prop :=
fun n l a => both (FitsTable l a) (someRule (fun b => Ready n a b))

def Extends : Nat → Ledger → Prop :=
fun n l => someRule (fun a => Completion n l a)

def TriangleLaw : Prop :=
allN (fun n => allSeen (fun x => allSeen (fun y => allSeen (fun z =>
  leN (gap n x z) (addN (gap n x y) (gap n y z))))))

def RuleLaw : Prop :=
allN (fun n => allRule (fun a => iffP (someRule (fun b => Ready n a b))
  (both (eqN (a empty) zero) (Directed n a))))

def FenceLaw : Prop :=
allN (fun n => allLedger (fun l => allSeen (fun x => allN (fun u =>
  both (iffP (leN (lower n l x) u) (Below n l x u))
       (iffP (leN u (upper n l x)) (Above n l x u))))))

def EnvelopeLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Consistent n l)
  (both (Completion n l (lower n l)) (Completion n l (upper n l)))))

def ExactLaw : Prop :=
allN (fun n => allLedger (fun l => iffP (Extends n l) (Consistent n l)))

def RowLaw : Prop :=
allN (fun n => allLedger (fun l => allSeen (fun x => allN (fun u =>
  iffP (Extends n (post x u l)) (both (Extends n l)
    (both (leN (lower n l x) u) (leN u (upper n l x))))))))

def ForcedLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun x => iffP (eqN (lower n l x) (upper n l x))
    (allRule (fun a => allRule (fun b =>
      implies (Completion n l a) (implies (Completion n l b) (eqN (a x) (b x))))))))))

def LeftView : Seen :=
firstTwo

def RightView : Seen :=
Join (singleton one) (singleton two)

def PairLaw : Prop :=
both (Extends three (post LeftView two noRows))
  (both (Extends three (post RightView zero noRows))
    (deny (Extends three (post LeftView two (post RightView zero noRows)))))

theorem triangle_law : TriangleLaw := by
  intro n x y z
  unfold leN addN gap
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count,count,count]
    cases a : x n <;> cases b : y n <;> cases c : z n <;> simp [a,b,c] at * <;> omega

private theorem count_gap (n : Nat) (x y : Seen) :
    count n x = count n (Meet x y) + gap n x y := by
  unfold gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,count]
    cases a : x n <;> cases b : y n <;> simp [Meet,andB,a,b] at * <;> omega

private theorem sub_gap {n : Nat} {x y : Seen} (p : Part n x y) :
    gap n x y=0 ∧ count n x+gap n y x=count n y := by
  unfold gap
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have u := ih (fun i h => p i (Nat.lt_succ_of_lt h))
    have e : x n=true → y n=true := p n (Nat.lt_succ_self _)
    rw [count,count,count,count]
    cases a : x n <;> cases b : y n <;> simp [a,b] at * <;> omega

private theorem empty_count (n : Nat) : count n empty=0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [count,ih];rfl

private theorem bottom (n : Nat) (x : Seen) : Part n empty x := fun _ _ h => by cases h
private theorem reflexive (n : Nat) (x : Seen) : Part n x x := fun _ _ h => h

theorem rule_law : RuleLaw := by
  intro n a
  refine Iff.trans (extension_law _ _) ?_
  constructor
  · rintro ⟨root,u⟩
    refine ⟨root,?_⟩
    intro x y
    have px : Part n (Meet x y) x := fun _ _ h => ((Bool.and_eq_true _ _).mp h).1
    have py : Part n (Meet x y) y := fun _ _ h => ((Bool.and_eq_true _ _).mp h).2
    have a1 := (u _ _ px).2
    have a2 := (u _ _ py).1
    have := count_gap n x y
    unfold leN addN at a1
    unfold leN at a2
    unfold leN addN
    omega
  · rintro ⟨root,c⟩
    refine ⟨root,?_⟩
    intro x y p
    have a1 := c x y
    have a2 := c y x
    have := sub_gap p
    unfold leN addN at a1 a2
    unfold both leN addN
    omega

private theorem lower_iff (n : Nat) (l : Ledger) (x : Seen) (u : Nat) :
    lower n l x ≤ u ↔ Below n l x u := by
  induction l with
  | nil =>
    constructor
    · intro _ y v h
      cases h
    · exact fun _ => Nat.zero_le u
  | cons p l ih =>
    obtain ⟨z,w⟩ := p
    rw [lower,Nat.max_le,ih]
    constructor
    · rintro ⟨a,g⟩ y v h
      rcases List.mem_cons.mp h with e|i
      · cases e
        unfold leN addN
        omega
      · exact g y v i
    · intro h
      have b := h z w (List.mem_cons.mpr (.inl rfl))
      unfold leN addN at b
      exact ⟨by omega,fun y v i => h y v (List.mem_cons.mpr (.inr i))⟩

private theorem upper_iff (n : Nat) (l : Ledger) (x : Seen) (u : Nat) :
    u ≤ upper n l x ↔ Above n l x u := by
  induction l with
  | nil =>
    constructor
    · intro h
      exact ⟨h,fun _ _ m => by cases m⟩
    · exact fun h => h.1
  | cons p l ih =>
    obtain ⟨z,w⟩ := p
    rw [upper,Nat.le_min,ih]
    constructor
    · rintro ⟨a,g⟩
      refine ⟨g.1,?_⟩
      intro y v h
      rcases List.mem_cons.mp h with e|i
      · cases e
        exact a
      · exact g.2 y v i
    · intro h
      exact ⟨h.2 z w (List.mem_cons.mpr (.inl rfl)),h.1,
         fun y v i => h.2 y v (List.mem_cons.mpr (.inr i))⟩

theorem fence_law : FenceLaw := by
  exact fun n l x u => ⟨lower_iff n l x u, upper_iff n l x u⟩

private theorem directedEnvelopes (n : Nat) (l : Ledger) :
    Directed n (lower n l) ∧ Directed n (upper n l) := by
  induction l with
  | nil =>
    constructor
    · exact fun _ _ => Nat.zero_le _
    · intro x y
      have w := count_gap n x y
      have t : Part n (Meet x y) y := fun _ _ h => ((Bool.and_eq_true _ _).mp h).2
      have := sub_gap t
      unfold leN addN
      rw [upper,upper]
      omega
  | cons p l ih =>
    obtain ⟨z,w⟩ := p
    constructor
    · intro x y
      have step := ih.1 x y
      have d := triangle_law n z x y
      unfold leN addN at step d ⊢
      rw [lower,lower]
      omega
    · intro x y
      have step := ih.2 x y
      have d := triangle_law n x y z
      unfold leN addN at step d ⊢
      rw [upper,upper]
      omega

private theorem ordered (n : Nat) (l : Ledger) (h : Consistent n l) (x : Seen) :
    lower n l x ≤ upper n l x := by
  apply (lower_iff _ _ _ _).mpr
  intro y v t
  have ylo : v ≤ upper n l y := (upper_iff _ _ _ _).mpr (h y v t)
  exact Nat.le_trans ylo ((directedEnvelopes n l).2 y x)

theorem envelope_law : EnvelopeLaw := by
  intro n l h
  have between := ordered n l h
  have covers (x : Seen) (u : Nat) (t : has l x u) :
      lower n l x=u ∧ upper n l x=u := by
    have g := ((upper_iff _ _ _ (upper n l x)).mp (Nat.le_refl _)).2 x u t
    have k := (lower_iff _ _ _ (lower n l x)).mp (Nat.le_refl _) x u t
    have s := (sub_gap (reflexive n x)).1
    have e := between x
    unfold leN addN at g k
    omega
  have ue : upper n l empty = 0 := by
    have k := ((upper_iff n l empty (upper n l empty)).mp (Nat.le_refl _)).1
    unfold leN at k
    rw [empty_count] at k
    omega
  have le := between empty
  obtain ⟨d,u⟩ := directedEnvelopes n l
  exact ⟨⟨fun _ _ t => (covers _ _ t).1,(rule_law n _).mpr ⟨show lower n l empty=0 by omega,d⟩⟩,
    fun _ _ t => (covers _ _ t).2,(rule_law n _).mpr ⟨ue,u⟩⟩

private theorem cap {n : Nat} {a : Rule} (r : someRule (fun b => Ready n a b)) (x : Seen) :
    a x ≤ count n x := by
  obtain ⟨b,h⟩ := r
  have e : a x + b x = count n x := h.1 x
  omega

theorem exact_law : ExactLaw := by
  intro n l
  constructor
  · rintro ⟨a,f,h⟩ x u t
    have d := ((rule_law n a).mp h).2
    have e : a x=u := f x u t
    subst u
    exact ⟨cap h _,fun y v b => by rw [←show a y=v from f y v b];exact d _ _⟩
  · intro h
    exact ⟨lower n l,(envelope_law n l h).1⟩

private theorem limits {n : Nat} {l : Ledger} {a : Rule} (h : Completion n l a) (x : Seen) :
    lower n l x ≤ a x ∧ a x ≤ upper n l x := by
  have d := ((rule_law n a).mp h.2).2
  constructor
  · apply (lower_iff _ _ _ _).mpr
    intro y v b
    rw [←show a y=v from h.1 y v b]
    exact d _ _
  · apply (upper_iff _ _ _ _).mpr
    exact ⟨cap h.2 _,fun y v b => by rw [←show a y=v from h.1 y v b];exact d _ _⟩

theorem row_law : RowLaw := by
  intro n l x u
  constructor
  · rintro ⟨a,h,r⟩
    have e : a x=u := h x u (List.mem_cons.mpr (.inl rfl))
    have c : Completion n l a :=
      ⟨fun _ _ t => h _ _ (List.mem_cons.mpr (.inr t)),r⟩
    rw [←e]
    exact ⟨⟨a,c⟩,limits c x⟩
  · rintro ⟨h,k,m⟩
    have ok := (exact_law n l).mp h
    have lo := (lower_iff n l x u).mp k
    have hi := (upper_iff n l x u).mp m
    apply (exact_law _ _).mpr
    intro y v t
    rcases List.mem_cons.mp t with e|old
    · cases e
      refine ⟨hi.1,?_⟩
      intro z w b
      rcases List.mem_cons.mp b with e|g
      · cases e
        exact Nat.le_add_right _ _
      · exact hi.2 _ _ g
    · refine ⟨(ok _ _ old).1,?_⟩
      intro z w b
      rcases List.mem_cons.mp b with e|g
      · cases e
        exact lo y v old
      · exact (ok _ _ old).2 _ _ g

theorem forced_law : ForcedLaw := by
  intro n l h x
  constructor
  · intro e a b ha hb
    have u := limits ha x
    have v := limits hb x
    unfold eqN at e ⊢
    omega
  · intro t
    obtain ⟨u,v⟩ := envelope_law n l ((exact_law _ _).mp h)
    exact t _ _ u v

private theorem singleton_ok {n u : Nat} {x : Seen} (v : u ≤ count n x) :
    Extends n (post x u noRows) := by
  apply (exact_law _ _).mpr
  intro y t e
  rcases List.mem_singleton.mp e with h
  cases h
  refine ⟨v,?_⟩
  intro z w b
  have f : (z,w)=(x,u) := List.mem_singleton.mp b
  cases f
  exact Nat.le_add_right _ _

theorem pair_law : PairLaw := by
  refine ⟨singleton_ok (Nat.le_refl 2),singleton_ok (Nat.zero_le _),?_⟩
  intro h
  have bothOK := (exact_law _ _).mp h
  have bad : 2 ≤ 1 := (bothOK LeftView two (List.mem_cons.mpr (.inl rfl))).2 RightView zero
    (List.mem_cons.mpr (.inr (List.mem_singleton.mpr rfl)))
  omega

end CompleteTable
